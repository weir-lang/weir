//! Implicit drops and unwind guards (surface.md §9): a Core W → Core W pass over a lowered
//! program. Here the pass's driver and the walk over one body (`BodyElab`: its slots and
//! scopes, the recursion over blocks, statements and expressions); below it, each called only
//! from here or from one before it: the capabilities in scope and where an abort lands
//! (`caps.rs`), the trace of sites and the guards placed from it (`guards.rs`), and the joins,
//! loops and exits (`control.rs`).

mod caps;
mod control;
mod guards;
mod leave;
mod order;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use super::{ExprTypes, SRule, SurfaceError};
use crate::check::{Index, Role};
use crate::syntax::{
    ANSWERED, Block, BlockId, Builtin, CapArg, CapArgKind, CapParam, Child, ChildMut, Expr, ExprId,
    ExprKind, FieldClause, FileId, FnDecl, Guard, HOME, HandlerDecl, ItemId, ItemNodes, Kind,
    MatchArm, MatchMode, Moved, Mutability, Param, Prefix, Program, Span, Stmt, Ty, TypeParam,
    needs_homed_let_annotation,
};

use caps::CapScopes;
use control::LoopFrame;
use guards::{Guarded, Site};
use leave::Deferred;

/// The prefix of the binder lowering gives a surface `_` over a by-value payload (`__w1`, …):
/// destroyed at its arm's end when the payload is destroyed implicitly, else `_` again
/// (decision 4306).
pub const WILD_SLOT: &str = "__w";

/// Puts each body's operands in written order (`order.rs`), then inserts every implicit `destroy` and unwind guard into `prog`, but in the leading items of
/// each list `done` counts (std's, elaborated with a `lower::StdBase`); `types` gives each
/// lowered expression's type and receives the types of the expressions this pass adds. Returns
/// the `S-Unwind` errors (surface.md §9.7).
/// `try_exits` are the `return`s a `?` made, error exits (§9.3).
pub fn elaborate(
    prog: &mut Program,
    types: &mut ExprTypes,
    try_exits: &HashSet<ExprId>,
    done: Prefix,
) -> Vec<SurfaceError> {
    // The index reads the whole program while the user's bodies are elaborated, so they are
    // elaborated as copies and put back; the prelude's are never printed.
    let user = |s: Span| s.file != FileId::Prelude;
    let idx = Index::new(prog);
    let mut pass = Pass {
        idx: &idx,
        try_exits,
        types,
        ids: IdGen {
            item: ItemId::FILE,
            items: prog.items.clone(),
        },
        errors: Vec::new(),
    };
    let mut bodies = Vec::new();
    let fns = prog.fns.iter().enumerate().skip(done.fns);
    for (i, f) in fns.filter(|(_, f)| user(f.span)) {
        let body = pass.body(&f.tparams, &f.caps, &f.body, |elab| {
            if f.is_root() {
                elab.push_root_caps(&f.caps);
            } else {
                elab.push_cap_params(&f.caps, Target::Boundary);
            }
            elab.push_param_scope(&f.params);
            elab.unset_out_params(&f.params);
        });
        bodies.push((BodyAt::Fn(i), body));
    }
    let externs = prog.externs.iter().enumerate().skip(done.externs);
    for (i, x) in externs.filter(|(_, x)| user(x.span)) {
        let Some(xb) = &x.body else { continue };
        let body = pass.body(&[], &[], xb, |elab| elab.push_param_scope(&x.params));
        bodies.push((BodyAt::Extern(i), body));
    }
    let handlers = prog.handlers.iter().enumerate().skip(done.handlers);
    for (i, h) in handlers.filter(|(_, h)| user(h.span)) {
        for (j, cl) in h.clauses.iter().enumerate() {
            let answers = (cl.cont.as_ref()).is_some_and(|k| k.starts_with(ANSWERED));
            let mut body = pass.body(&h.tparams, &h.caps, &cl.body, |elab| {
                elab.push_cap_params(&h.caps, Target::Boundary);
                if answers {
                    // Its parameters end with its value, before the caller goes on with it.
                    elab.push_param_scope(&[]);
                    elab.answering = answering(&cl.body).map(|b| (b.id, &cl.params[..]));
                } else {
                    elab.push_param_scope(&cl.params);
                }
                if let Some(k) = &cl.cont {
                    elab.declare_cont(k, &h.effect, &cl.op, cl.kind);
                }
            });
            if answers {
                lone_answer(&mut body);
            }
            bodies.push((BodyAt::Clause(i, j), body));
        }
        let finally = match &h.finally {
            Some(fb) => Some(pass.body(&h.tparams, &h.caps, fb, |elab| {
                elab.push_cap_params(&h.caps, Target::Boundary);
                if let Some(cap) = &h.finally_cap {
                    elab.push_handler_cap(&h.name, cap);
                }
                elab.push_field_scope(&h.fields, None);
            })),
            None => pass.state_drop(h),
        };
        bodies.extend(finally.map(|b| (BodyAt::Finally(i), b)));
    }
    let structs = prog.structs.iter().enumerate().skip(done.structs);
    for (i, s) in structs.filter(|(_, s)| user(s.span)) {
        if let Some(d) = &s.drop {
            let body = pass.body(&s.tparams, &d.caps, &d.body, |elab| {
                elab.push_cap_params(&d.caps, Target::Boundary);
                elab.push_field_scope(&s.fields, Some(&d.body));
            });
            bodies.push((BodyAt::Drop(i), body));
        }
    }
    // A `const` initialiser runs under the compile-time root (surface.md §7).
    let consts = prog.consts.iter().enumerate().skip(done.consts);
    for (i, c) in consts.filter(|(_, c)| user(c.span)) {
        let body = pass.body(&[], &c.caps, &c.body, |elab| elab.push_root_caps(&c.caps));
        bodies.push((BodyAt::Const(i), pass.initialiser(body, &c.ty)));
    }
    let Pass {
        mut errors, ids, ..
    } = pass;
    // A body elaborated twice (a closure literal's clause, its stand-in and its instance)
    // reports each error once.
    let mut seen = HashSet::new();
    errors.retain(|e| seen.insert((e.span, e.rule, e.msg.clone())));
    prog.items = ids.items;
    for (at, b) in bodies {
        match at {
            BodyAt::Fn(i) => prog.fns[i].body = b,
            BodyAt::Extern(i) => prog.externs[i].body = Some(b),
            BodyAt::Clause(i, j) => prog.handlers[i].clauses[j].body = b,
            BodyAt::Finally(i) => prog.handlers[i].finally = Some(b),
            BodyAt::Drop(i) => prog.structs[i].drop.as_mut().expect("has a drop body").body = b,
            BodyAt::Const(i) => prog.consts[i].body = b,
        }
    }
    errors
}

/// Where an elaborated body goes back: an item by its index in its `Program` list.
enum BodyAt {
    Fn(usize),
    Extern(usize),
    /// A handler's clause.
    Clause(usize, usize),
    /// A handler's `finally`.
    Finally(usize),
    /// A struct's drop glue.
    Drop(usize),
    Const(usize),
}

/// What every body's elaboration shares: the program's declarations, the expression types,
/// the fresh ids and the errors.
struct Pass<'a, 'p> {
    idx: &'a Index<'p>,
    try_exits: &'a HashSet<ExprId>,
    types: &'a mut ExprTypes,
    ids: IdGen,
    errors: Vec<SurfaceError>,
}

impl<'p> Pass<'_, 'p> {
    /// `body` elaborated after `scope` declares what is in scope at its start; its new nodes
    /// are numbered after its item's.
    fn body(
        &mut self,
        tparams: &[TypeParam],
        caps: &[CapParam],
        body: &Block,
        scope: impl FnOnce(&mut BodyElab<'_, 'p>),
    ) -> Block {
        self.ids.item = body.id.item;
        let mut body = body.clone();
        let assigned = order::order_body(
            self.idx,
            tparams,
            caps,
            self.types,
            &mut self.ids,
            &mut body,
        );
        let mut elab = self.elab(body.id.item, tparams);
        elab.assigned = assigned;
        scope(&mut elab);
        elab.elaborate_body_root(&mut body);
        body
    }

    fn elab<'s>(&'s mut self, item: ItemId, tparams: &'s [TypeParam]) -> BodyElab<'s, 'p> {
        self.ids.item = item;
        BodyElab::new(
            self.idx,
            self.try_exits,
            tparams,
            self.types,
            &mut self.ids,
            &mut self.errors,
        )
    }

    /// §9.9: the `finally` of handler `h`, which writes none, where a field is destroyed
    /// implicitly: each such field in declaration order, at its declaration. `None` where no
    /// field is, and where a linear one is, whose consumer only a written `finally` can name.
    fn state_drop(&mut self, h: &HandlerDecl) -> Option<Block> {
        let mut elab = self.elab(h.span.item, &h.tparams);
        let linear = |f: &Param| elab.idx.is_linear_with(&f.ty, elab.tparams.into());
        if h.fields.iter().any(linear) {
            return None;
        }
        elab.push_field_scope(&h.fields, None);
        let mut stmts = Vec::new();
        for (id, f) in (0..h.fields.len()).rev().zip(&h.fields) {
            if elab.slots[id].implicit {
                elab.push_destroys(&[id], f.span, &mut stmts);
            }
        }
        (!stmts.is_empty()).then(|| Block {
            stmts,
            tail: None,
            span: h.span,
            end: h.span,
            id: elab.ids.block(),
        })
    }

    /// A `const` of type `ty`'s elaborated body as its one expression (syntax.md `const`): a
    /// block when elaboration put statements before its value.
    fn initialiser(&mut self, body: Block, ty: &Ty) -> Block {
        if body.stmts.is_empty() {
            return body;
        }
        let (span, end) = (body.span, body.end);
        let id = self.ids.expr();
        self.types.push(id, ty.clone());
        let kind = ExprKind::Block(body);
        Block {
            stmts: Vec::new(),
            tail: Some(Box::new(Expr { kind, span, id })),
            span,
            end,
            id: self.ids.block(),
        }
    }
}

/// The node numbering of every item, continued for the item whose body is elaborated.
struct IdGen {
    item: ItemId,
    items: Vec<ItemNodes>,
}

impl IdGen {
    fn expr(&mut self) -> ExprId {
        let n = &mut self.items[self.item.index()];
        let local = n.exprs;
        n.exprs += 1;
        ExprId {
            item: self.item,
            local,
        }
    }

    fn block(&mut self) -> BlockId {
        let n = &mut self.items[self.item.index()];
        let local = n.blocks;
        n.blocks += 1;
        BlockId {
            item: self.item,
            local,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Target {
    Boundary,
    With(u32),
}

impl Target {
    /// Whether this target binds outside code that started when `mark` withs had been
    /// numbered: with ids grow in visiting order, so a `with` still active at an abort point
    /// that started before that code encloses it.
    fn encloses(self, mark: u32) -> bool {
        match self {
            Target::Boundary => true,
            Target::With(id) => id < mark,
        }
    }
}

#[derive(Clone, Debug)]
struct CapSig {
    target: Target,
    /// The effect the binder serves, which it also serves the effects of (`Index::includes`).
    effect: Rc<str>,
    /// The effect's arguments, where the binder declares them (a capability parameter's);
    /// empty when unknown here (a `with`'s).
    args: Rc<[Ty]>,
    /// Each op's kind as the binder supplies it; shared by the scopes that see the binder.
    kinds: Rc<BTreeMap<String, Kind>>,
}

impl CapSig {
    fn op_aborts(&self, op: &str, shielded: bool) -> bool {
        self.kinds
            .get(op)
            .is_some_and(|&k| kind_aborts(k, shielded))
    }

    fn any_aborts(&self, shielded: bool) -> bool {
        self.kinds.values().any(|&k| kind_aborts(k, shielded))
    }
}

/// Whether an op of kind `k` aborts; a `once` op does not inside a shield of its target.
fn kind_aborts(k: Kind, shielded: bool) -> bool {
    !(shielded && k == Kind::Once) && k.edges().a
}

#[derive(Clone, Debug)]
struct SlotInfo {
    /// The binder's, or `self.f` for a field of the state a `finally` or drop glue ends.
    name: String,
    /// The field, for such a slot: no binder, so it is moved out to be destroyed.
    field: Option<String>,
    ty: Ty,
    implicit: bool,
    /// Its type's canonical abort consumer, when the slot is *abort-implicit* (§9.6): its type
    /// is linear and designates one (`#[on_abort = g]`, R-Canonical), or is a box of one. Rule 6
    /// guards it with `on_abort x`, a box with the call written out; rules 1–5 never touch it.
    canon: Option<String>,
    /// `next_with_id` where it is declared: the targets that enclose its scope (`Target::encloses`).
    with_mark: u32,
    /// The tick at which its scope closed, once it has.
    closed: Option<u64>,
}

/// A body's record for the unwind guards (§9.6–9.7): its abort points, the moves of slots,
/// and the sites a guard may wrap (statements and abort points), nested as written.
#[derive(Clone, Default)]
struct Trace {
    points: Vec<PointRec>,
    moves: Vec<MoveRec>,
    sites: Vec<Site>,
    /// The sites being visited, innermost last.
    open: Vec<usize>,
    /// The sites no other site of this trace contains.
    roots: Vec<usize>,
}

/// An abort point on a live path: where it may abort to and the slots owned there, after
/// its operands moved into it.
#[derive(Clone, Debug)]
struct PointRec {
    targets: Vec<Target>,
    owned: Vec<bool>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Flow {
    owned: Vec<bool>,
    dead: bool,
    /// Moves (indices into `Trace::moves`) whose value is still an operand nothing has taken
    /// yet on this path, ascending.
    inflight: Vec<usize>,
    /// The slots whose storage is not initialised yet (R-Init), each with its fields that are:
    /// a `let x: T;` local, not owned until it is, and an `&out` parameter, for its referent.
    unset: BTreeMap<usize, BTreeSet<String>>,
}

/// What an assignment initialises, overwriting nothing.
enum Init {
    /// A slot's whole storage, or a moved-out field of `self`.
    Whole(usize),
    /// A field of a slot's uninitialised storage.
    Field(usize, String),
    /// What Core W refuses as R-Init: a path inside such a field, or a reflected field.
    Refused,
}

impl Flow {
    fn get(&self, id: usize) -> bool {
        self.owned.get(id).copied().unwrap_or(false)
    }

    fn set(&mut self, id: usize, val: bool) {
        if id >= self.owned.len() {
            self.owned.resize(id + 1, false);
        }
        self.owned[id] = val;
    }

    /// The values moved since `moves_start` reached what takes them (a callee, a binding, a
    /// store, a `match`): they are no longer in flight.
    fn settle(&mut self, moves_start: usize) {
        self.inflight.retain(|&i| i < moves_start);
    }
}

#[derive(Clone, Debug)]
struct MoveRec {
    slot: usize,
    span: Span,
    /// `next_with_id` at the move: the targets an abort leaves its value behind for.
    with_mark: u32,
}

/// A lexical scope's slots.
#[derive(Default)]
struct Scope {
    /// In declaration order.
    ids: Vec<usize>,
    /// The implicit ones (`SlotInfo::implicit`), in declaration order.
    implicit: Vec<usize>,
    /// The ones rule 6 guards, the implicit and the abort-implicit, in declaration order.
    unwind: Vec<usize>,
}

struct BodyElab<'a, 'p> {
    idx: &'a Index<'p>,
    /// The `return`s a `?` made: error exits (§9.3, `visit_exit`).
    try_exits: &'a HashSet<ExprId>,
    tparams: &'a [TypeParam],
    types: &'a mut ExprTypes,
    ids: &'a mut IdGen,
    errors: &'a mut Vec<SurfaceError>,
    slots: Vec<SlotInfo>,
    /// The slots declared in each lexical scope.
    scopes: Vec<Scope>,
    /// The slots in scope by name, in declaration order: `lookup_slot` takes the last.
    in_scope: HashMap<String, Vec<usize>>,
    /// The body's `&out` parameters, whose referents start uninitialised (`Flow::unset`).
    entry_unset: BTreeMap<usize, BTreeSet<String>>,
    /// The locals the body assigns whole.
    assigned: HashSet<String>,
    /// The block whose value answers the op of the clause elaborated, not yet entered, and the
    /// clause's parameters, which are its slots (surface.md §3 "Answering clauses").
    answering: Option<(BlockId, &'a [Param])>,
    /// Every implicit slot (`SlotInfo::implicit`), ascending.
    implicit_slots: Vec<usize>,
    /// The fields of `self` drop glue stores to whole, whose types are implicit, each with where
    /// the last such store may still run: its start, or the end of the outermost loop it is in.
    /// A join before that evens the field out (`join_moves`), since the store needs to know
    /// whether an old value is there; no other join does, the glue's end taking what is left.
    refills: BTreeMap<usize, u32>,
    /// Every abort-implicit slot (`SlotInfo::canon`), ascending.
    canon_slots: Vec<usize>,
    /// Capability bindings per lexical scope.
    cap_scopes: CapScopes,
    /// The scope of `cap_scopes` the innermost closure's boundary pushed (0 outside any): it
    /// holds every capability name visible below it.
    closure_caps: usize,
    /// Active `with` ids from outermost to innermost in the current body.
    active_withs: Vec<u32>,
    next_with_id: u32,
    /// Active `shield` depth: `Some(with_len)` of the outermost shield.
    shield: Option<usize>,
    loops: Vec<LoopFrame>,
    /// `scope_depth` at the root of the current body (fn, clause, finally, drop, or closure).
    body_scope: usize,
    /// The slots a closure's body captures are those below it (0 outside any).
    captured: usize,
    next_temp: u32,
    /// The block tails that are this pass's own scope-end temporaries (`temp_tail`).
    temp_tails: HashSet<ExprId>,
    /// The abort targets of each let-bound closure's body, by slot: calling it aborts there.
    closure_targets: BTreeMap<usize, Vec<Target>>,
    /// The implicit guards placed so far, by the expression each wraps (§9.6).
    guards: HashMap<ExprId, Guarded>,
    /// The `with`s around the code visited whose exits are written after them, innermost last.
    deferred: Vec<Deferred>,
    /// What each local may borrow, by the locals its values named.
    holds: BTreeMap<usize, BTreeSet<usize>>,
    /// The error exits written after a `with` (`error_exit`).
    moved_exits: HashSet<ExprId>,
    /// Counts site starts and scope ends, so a site knows which slots are still in scope.
    tick: u64,
    /// The `S-Unwind` errors reported, by slot and move, so each is reported once; and the
    /// `S-Unsafe` ones, by slot and place.
    reported: HashSet<(usize, Span)>,
    /// How many `unsafe { … }` blocks enclose the code visited, outside closures (§9.8).
    unsafe_depth: u32,
}

impl<'a, 'p> BodyElab<'a, 'p> {
    fn new(
        idx: &'a Index<'p>,
        try_exits: &'a HashSet<ExprId>,
        tparams: &'a [TypeParam],
        types: &'a mut ExprTypes,
        ids: &'a mut IdGen,
        errors: &'a mut Vec<SurfaceError>,
    ) -> Self {
        BodyElab {
            idx,
            try_exits,
            tparams,
            types,
            ids,
            errors,
            slots: Vec::new(),
            scopes: Vec::new(),
            in_scope: HashMap::new(),
            entry_unset: BTreeMap::new(),
            assigned: HashSet::new(),
            answering: None,
            implicit_slots: Vec::new(),
            refills: BTreeMap::new(),
            deferred: Vec::new(),
            holds: BTreeMap::new(),
            moved_exits: HashSet::new(),
            canon_slots: Vec::new(),
            cap_scopes: CapScopes::default(),
            closure_caps: 0,
            active_withs: Vec::new(),
            next_with_id: 0,
            shield: None,
            loops: Vec::new(),
            body_scope: 0,
            captured: 0,
            next_temp: 0,
            temp_tails: HashSet::new(),
            closure_targets: BTreeMap::new(),
            guards: HashMap::new(),
            tick: 0,
            reported: HashSet::new(),
            unsafe_depth: 0,
        }
    }

    /// §9.8: nothing implicit is placed inside `unsafe { … }`. Slots `ids`, destroyed at `span`
    /// (`guard`: by an unwind guard there) where the code is inside one, are each S-Unsafe.
    fn unsafe_destroys(&mut self, ids: &[usize], span: Span, guard: bool) {
        for &id in ids {
            if !self.reported.insert((id, span)) {
                continue;
            }
            let name = &self.slots[id].name;
            let msg = if guard {
                let written = match self.slots[id].canon {
                    Some(_) => format!("on_abort {name}"),
                    None => format!("on_abort {{ destroy {name} }}"),
                };
                format!(
                    "inside `unsafe {{ … }}` no unwind guard is placed implicitly, and `{name}` needs one where this may abort: write `{written}` on it, or abort outside the block, so the destructions `unsafe` code runs are written in it"
                )
            } else {
                format!(
                    "inside `unsafe {{ … }}` nothing is destroyed implicitly, and `{name}` would be destroyed here: write `destroy {name}` where it should end, or move it, so the destructions `unsafe` code runs are written in it"
                )
            };
            self.errors
                .push(SurfaceError::new(SRule::Unsafe, span, msg));
        }
    }

    fn is_implicit(&self, ty: &Ty) -> bool {
        self.idx.must_destroy_with(ty, self.tparams.into())
            && !self.idx.is_linear_with(ty, self.tparams.into())
    }

    /// The canonical abort consumer of a value of type `ty` that is *abort-implicit* (§9.6): a
    /// linear struct, or a box of one, whose declaration designates one (`#[on_abort = g]`,
    /// R-Canonical). A type parameter never is, nor a struct whose `g` names no function: that
    /// is R-Canonical at the declaration (the checker's), and the value is plain linear here.
    fn canon_consumer(&self, ty: &Ty) -> Option<String> {
        let n = match ty {
            Ty::Named(n, ..) => n,
            Ty::Boxed(_, inner) => match &**inner {
                Ty::Named(n, ..) => n,
                _ => return None,
            },
            _ => return None,
        };
        let g = self.idx.struct_decl(n)?.on_abort.as_ref()?;
        self.idx.fn_decl(g)?;
        (self.idx.is_linear_with(ty, self.tparams.into())).then(|| g.clone())
    }

    /// Whether slot `id` is a box of an abort-implicit struct, whose consumer takes the payload.
    fn boxed_canon(&self, id: usize) -> bool {
        let s = &self.slots[id];
        s.canon.is_some() && matches!(s.ty, Ty::Boxed(..))
    }

    /// A guard the program wrote as the shorthand `on_abort x`, `x` a box: the call written out
    /// (`push_consume`), or `S-Cap` where no binder here serves its consumer. `None` for any
    /// other `x`, and inside `unsafe`, whose code writes what it frees (§9.8).
    fn boxed_shorthand(&mut self, x: &str, span: Span) -> Option<Guard> {
        let id = self.lookup_slot(x).filter(|&id| self.boxed_canon(id))?;
        if self.unsafe_depth > 0 {
            return None;
        }
        let mut stmts = Vec::new();
        match self.canon_caps(id) {
            Ok(caps) => self.push_consume(id, &caps, span, &mut stmts),
            Err(effect) => {
                let msg = self.canon_cap_msg(id, &effect, "where this may abort");
                self.errors.push(SurfaceError::new(SRule::Cap, span, msg));
            }
        }
        Some(Guard::Block(Block {
            stmts,
            tail: None,
            span,
            end: span,
            id: self.ids.block(),
        }))
    }

    fn is_copy(&self, ty: &Ty) -> bool {
        self.idx.is_copy_with(ty, self.tparams.into())
    }

    fn fresh_temp(&mut self) -> String {
        self.next_temp += 1;
        format!("__t{}", self.next_temp)
    }

    /// A block tail reading scope-end temporary `tmp`, recorded so a later scope end that
    /// destroys more slots before it reuses the temporary.
    fn temp_tail(&mut self, tmp: String, ty: Ty, span: Span) -> Box<Expr> {
        let e = self.mk_expr(ExprKind::Var(tmp), ty, span);
        self.temp_tails.insert(e.id);
        Box::new(e)
    }

    fn mk_expr(&mut self, kind: ExprKind, ty: Ty, span: Span) -> Expr {
        let id = self.ids.expr();
        self.types.push(id, ty);
        Expr { kind, span, id }
    }

    fn mk_destroy_stmt(&mut self, var: String, span: Span) -> Stmt {
        let e = self.mk_expr(ExprKind::Destroy { caps: None, var }, Ty::Unit, span);
        Stmt::Expr(e)
    }

    /// The type lowering or this pass gave `id`: every expression has one.
    fn expr_ty(&self, id: ExprId) -> &Ty {
        &self.types[id]
    }

    fn is_never(&self, id: ExprId) -> bool {
        *self.expr_ty(id) == Ty::Never
    }

    /// Code after an expression of type `!` is unreachable.
    fn note_never(&self, id: ExprId, flow: &mut Flow) {
        if self.is_never(id) {
            flow.dead = true;
        }
    }

    /// A clause's continuation `k` of op `op` of `effect`, resumed at `kind`.
    fn declare_cont(&mut self, k: &str, effect: &str, op: &str, kind: Kind) {
        let k_ty = (self.idx.op(effect, op)).map_or(Ty::Unit, |op| op.ret.clone());
        self.declare_slot(k, Ty::Cont(Box::new(k_ty), kind));
    }

    fn push_param_scope(&mut self, params: &[Param]) {
        self.scopes.push(Scope::default());
        for p in params {
            self.declare_slot(&p.name, p.ty.clone());
        }
    }

    /// The referent of each `&out` parameter of the function just entered starts uninitialised.
    fn unset_out_params(&mut self, params: &[Param]) {
        for p in params.iter().filter(|p| p.out) {
            let id = self.lookup_slot(&p.name).expect("a parameter is a slot");
            self.entry_unset.insert(id, BTreeSet::new());
        }
    }

    /// The fields of `self` that a `finally` or drop glue owns, a slot each (core.md §3.2, R-With
    /// clause 12), the last declared first: as a struct's are, they are destroyed in declaration
    /// order, slots in reverse. A `finally` ends them, so its implicit ones are destroyed
    /// where its locals are; `glue`, a struct's drop body, only moves them, its struct's fields
    /// being destroyed after it. A linear one is the body's to consume, with no guard:
    /// `on_abort x` names a local.
    fn push_field_scope(&mut self, fields: &[Param], glue: Option<&Block>) {
        self.scopes.push(Scope::default());
        for f in fields.iter().rev() {
            let slot = SlotInfo {
                name: format!("self.{}", f.name),
                field: Some(f.name.clone()),
                ty: f.ty.clone(),
                implicit: glue.is_none() && self.is_implicit(&f.ty),
                canon: None,
                with_mark: self.next_with_id,
                closed: None,
            };
            self.push_slot(slot);
        }
        if let Some(b) = glue {
            self.note_refills(Child::Block(b), None);
        }
    }

    /// Records in `refills` the stores to a whole field of `self` under `n`, code of drop glue
    /// whose outermost enclosing loop ends at `looped`.
    fn note_refills(&mut self, n: Child<'_>, looped: Option<u32>) {
        let mut looped = looped;
        if let Child::Expr(e) = n {
            match &e.kind {
                ExprKind::Loop(..) | ExprKind::For { .. } => looped = looped.or(Some(e.span.hi)),
                ExprKind::Assign(place, _) => {
                    if let ExprKind::Field(b, f) = &place.kind
                        && matches!(&b.kind, ExprKind::Var(x) if x == "self")
                        && let Some(id) = self.lookup_slot(&format!("self.{f}"))
                        && self.is_implicit(&self.slots[id].ty)
                    {
                        let at = self.refills.entry(id).or_default();
                        *at = (*at).max(looped.unwrap_or(e.span.lo));
                    }
                }
                _ => {}
            }
        }
        n.children(|c| self.note_refills(c, looped));
    }

    fn declare_slot(&mut self, name: &str, ty: Ty) -> usize {
        let slot = SlotInfo {
            name: name.to_string(),
            field: None,
            implicit: self.is_implicit(&ty),
            canon: self.canon_consumer(&ty),
            ty,
            with_mark: self.next_with_id,
            closed: None,
        };
        self.push_slot(slot)
    }

    fn push_slot(&mut self, slot: SlotInfo) -> usize {
        let implicit = slot.implicit;
        let unwind = implicit || slot.canon.is_some();
        let id = self.slots.len();
        if slot.canon.is_some() {
            self.canon_slots.push(id);
        }
        if implicit {
            self.implicit_slots.push(id);
        }
        if let Some(s) = self.scopes.last_mut() {
            s.ids.push(id);
            if implicit {
                s.implicit.push(id);
            }
            if unwind {
                s.unwind.push(id);
            }
            self.in_scope.entry(slot.name.clone()).or_default().push(id);
        }
        self.slots.push(slot);
        id
    }

    /// Leaves the innermost scope, its slots no longer found by name; its slots.
    fn leave_scope(&mut self) -> Vec<usize> {
        let ids = self.scopes.pop().unwrap_or_default().ids;
        for &id in ids.iter().rev() {
            let shadowed = self.in_scope.get_mut(&self.slots[id].name);
            let popped = shadowed.and_then(Vec::pop);
            debug_assert_eq!(popped, Some(id), "scopes nest");
        }
        ids
    }

    /// Ends the innermost scope: its slots are out of scope from here on.
    fn pop_scope(&mut self) {
        self.tick += 1;
        for id in self.leave_scope() {
            self.slots[id].closed = Some(self.tick);
        }
    }

    /// The innermost slot in scope named `name`.
    fn lookup_slot(&self, name: &str) -> Option<usize> {
        self.in_scope.get(name)?.last().copied()
    }

    /// Elaborates a body whose parameters, if any, are the innermost scope, then places its
    /// implicit guards.
    fn elaborate_body_root(&mut self, body: &mut Block) {
        let mut flow = Flow {
            owned: vec![true; self.slots.len()],
            unset: std::mem::take(&mut self.entry_unset),
            ..Flow::default()
        };
        if self.scopes.is_empty() {
            self.scopes.push(Scope::default());
        }
        self.body_scope = 0;
        self.traced(|s, t| s.elaborate_block_in_current_scope(body, &mut flow, t));
        self.pop_scope();
        let guards = std::mem::take(&mut self.guards);
        if !guards.is_empty() {
            self.apply_guards(ChildMut::Block(body), &guards);
        }
    }

    fn elaborate_block(&mut self, b: &mut Block, flow: &mut Flow, t: &mut Trace) {
        self.scopes.push(Scope::default());
        if let Some((_, params)) = self.answering.take_if(|(at, _)| *at == b.id) {
            for p in params {
                let id = self.declare_slot(&p.name, p.ty.clone());
                flow.set(id, true);
            }
        }
        self.elaborate_block_in_current_scope(b, flow, t);
        self.pop_scope();
    }

    fn elaborate_block_in_current_scope(&mut self, b: &mut Block, flow: &mut Flow, t: &mut Trace) {
        let old_stmts = std::mem::take(&mut b.stmts);
        let mut new_stmts = Vec::with_capacity(old_stmts.len());

        for s in old_stmts {
            match s {
                Stmt::Let {
                    name,
                    ty,
                    ty_span,
                    mut init,
                    span,
                } => {
                    let moves_start = t.moves.len();
                    self.visit_guarded(&mut init, span, flow, t);
                    flow.settle(moves_start);
                    let slot_ty = ty.clone().unwrap_or_else(|| self.expr_ty(init.id).clone());
                    if slot_ty == Ty::Never {
                        flow.dead = true;
                    }
                    let id = self.declare_slot(&name, slot_ty);
                    self.note_holds(id, &init);
                    let uninit = matches!(init.kind, ExprKind::Uninit);
                    flow.set(id, !uninit);
                    if uninit {
                        flow.unset.insert(id, BTreeSet::new());
                    }
                    if let ExprKind::Closure { .. } = &init.kind {
                        let mut targets = Vec::new();
                        self.outer_targets(Child::Expr(&init), &mut Vec::new(), &mut targets);
                        self.closure_targets.insert(id, targets);
                    }
                    new_stmts.push(Stmt::Let {
                        name,
                        ty,
                        ty_span,
                        init,
                        span,
                    });
                }
                Stmt::Expr(mut e) => {
                    let span = e.span;
                    let moves_start = t.moves.len();
                    self.elaborate_stmt(&mut e, flow, t, &mut new_stmts);
                    flow.settle(moves_start);
                    // §9.5 Discarded values.
                    let ety = self.expr_ty(e.id);
                    if self.is_implicit(ety) {
                        let ety = ety.clone();
                        if self.unsafe_depth > 0 {
                            let msg = "inside `unsafe { … }` nothing is destroyed implicitly, and this statement's value would be destroyed here: bind it and write its `destroy`, so the destructions `unsafe` code runs are written in it";
                            self.errors
                                .push(SurfaceError::new(SRule::Unsafe, span, msg));
                        }
                        let (tmp, tmp_id) = self.bind_temp(e, ety, span, &mut new_stmts);
                        flow.set(tmp_id, false);
                        new_stmts.push(self.mk_destroy_stmt(tmp, span));
                    } else {
                        new_stmts.push(Stmt::Expr(e));
                    }
                }
            }
        }

        if let Some(tail) = &mut b.tail {
            self.elaborate_stmt(tail, flow, t, &mut new_stmts);
        }

        // §9.1 Scope end: every implicit slot declared in this block and still owned is destroyed,
        // in reverse declaration order.
        let to_destroy = self.owned_implicit_in_scope(self.scopes.len() - 1, flow);
        if !to_destroy.is_empty() {
            let end_span = b.end;
            for &id in &to_destroy {
                flow.set(id, false);
            }
            let tail_ty = b.tail.as_ref().map(|t| self.expr_ty(t.id).clone());
            match (b.tail.take(), tail_ty) {
                (Some(tail), Some(tty)) if tty != Ty::Never && tty != Ty::Unit => {
                    let (tmp, tmp_id) =
                        self.bind_temp(*tail, tty.clone(), end_span, &mut new_stmts);
                    flow.set(tmp_id, false);
                    self.push_destroys(&to_destroy, end_span, &mut new_stmts);
                    b.tail = Some(self.temp_tail(tmp, tty, end_span));
                }
                (Some(tail), Some(Ty::Unit)) => {
                    new_stmts.push(Stmt::Expr(*tail));
                    self.push_destroys(&to_destroy, end_span, &mut new_stmts);
                }
                (Some(tail), _) => b.tail = Some(tail),
                (None, _) => self.push_destroys(&to_destroy, end_span, &mut new_stmts),
            }
        }

        b.stmts = new_stmts;
    }

    /// `let __tN = init;` with `__tN` a fresh slot of type `ty`, pushed to `out`.
    fn bind_temp(
        &mut self,
        init: Expr,
        ty: Ty,
        span: Span,
        out: &mut Vec<Stmt>,
    ) -> (String, usize) {
        let tmp = self.fresh_temp();
        let annotation = temp_annotation(&ty, &init);
        let id = self.declare_slot(&tmp, ty);
        out.push(Stmt::Let {
            name: tmp.clone(),
            ty: annotation,
            ty_span: span,
            init,
            span,
        });
        (tmp, id)
    }

    /// `destroy x;` for each slot of `ids` in order, pushed to `out`: S-Unsafe inside `unsafe`.
    fn push_destroys(&mut self, ids: &[usize], span: Span, out: &mut Vec<Stmt>) {
        if self.unsafe_depth > 0 {
            self.unsafe_destroys(ids, span, false);
        }
        for &id in ids {
            let mut name = self.slots[id].name.clone();
            if let Some(f) = self.slots[id].field.clone() {
                // `destroy` names a local, so a field is moved out first, to its own name: the
                // body's locals, declared after it, are gone where it is destroyed.
                let state = self.mk_expr(ExprKind::Var("self".into()), Ty::Error, span);
                let ty = self.slots[id].ty.clone();
                name = f.clone();
                let field = ExprKind::Field(Box::new(state), f);
                let init = self.mk_expr(field, ty.clone(), span);
                out.push(Stmt::Let {
                    name: name.clone(),
                    ty: temp_annotation(&ty, &init),
                    ty_span: span,
                    init,
                    span,
                });
            }
            out.push(self.mk_destroy_stmt(name, span));
        }
    }

    /// The implicit slots of scope `scope_idx` owned in `flow`, in reverse declaration order.
    fn owned_implicit_in_scope(&self, scope_idx: usize, flow: &Flow) -> Vec<usize> {
        if flow.dead {
            return Vec::new();
        }
        (self.scopes[scope_idx].implicit.iter().rev())
            .copied()
            .filter(|&id| flow.get(id))
            .collect()
    }

    /// `x = …` to `x`, an owned implicit slot: its slot.
    fn reassigned_owned_implicit(&self, e: &Expr, flow: &Flow) -> Option<usize> {
        if flow.dead {
            return None;
        }
        if let ExprKind::Assign(lhs, _) = &e.kind
            && let ExprKind::Var(name) = &lhs.kind
            && let Some(id) = self.lookup_slot(name)
            && self.slots[id].implicit
            && flow.get(id)
        {
            return Some(id);
        }
        None
    }

    /// What an assignment to `place` initialises on this path; `None` where it overwrites.
    fn initialises(&self, place: &Expr, flow: &Flow) -> Option<Init> {
        if let ExprKind::Field(b, f) = &place.kind
            && matches!(&b.kind, ExprKind::Var(x) if x == "self")
        {
            let id = self.lookup_slot(&format!("self.{f}"))?;
            return (!flow.get(id)).then_some(Init::Whole(id));
        }
        if flow.unset.is_empty() {
            return None;
        }
        let mut root = place;
        while let ExprKind::Field(b, _) | ExprKind::ReflectField(b, _) | ExprKind::Deref(b, _) =
            &root.kind
        {
            root = b;
        }
        let ExprKind::Var(x) = &root.kind else {
            return None;
        };
        let id = self.lookup_slot(x)?;
        let set = flow.unset.get(&id)?;
        // The slot's storage: the local, or what an `&out` parameter points at.
        let storage = |e: &Expr| match &e.kind {
            ExprKind::Var(_) => true,
            ExprKind::Deref(b, _) => {
                matches!(b.kind, ExprKind::Var(_)) && matches!(self.slots[id].ty, Ty::Borrow(..))
            }
            _ => false,
        };
        match &place.kind {
            ExprKind::Field(b, f) if storage(b) => {
                (!set.contains(f)).then(|| Init::Field(id, f.clone()))
            }
            _ if storage(place) => Some(Init::Whole(id)),
            _ => Some(Init::Refused),
        }
    }

    /// Records what an assignment, or a call's `&out` argument, initialised: storage is owned
    /// once every field of its struct is set.
    fn note_init(&self, init: Init, flow: &mut Flow) {
        let id = match init {
            Init::Whole(id) => id,
            Init::Field(id, f) => {
                let set = flow.unset.entry(id).or_default();
                set.insert(f);
                let ty = match &self.slots[id].ty {
                    Ty::Borrow(_, referent, _) => referent,
                    ty => ty,
                };
                if let Ty::Named(n, ..) = ty
                    && let Some(s) = self.idx.struct_decl(n)
                    && set.len() < s.fields.len()
                {
                    return;
                }
                id
            }
            Init::Refused => return,
        };
        flow.unset.remove(&id);
        flow.set(id, true);
    }

    /// Whether an assignment to `place` stores over a value that is destroyed implicitly and is
    /// not the body's own slot, which it could destroy first: a path inside one or behind a
    /// borrow, or a local a closure captures, which its body borrows.
    fn overwrites(&self, place: &Expr, flow: &Flow) -> bool {
        let captured = |x: &str| {
            let slot = self.lookup_slot(x);
            slot.is_some_and(|id| id < self.captured && flow.get(id))
        };
        !flow.dead
            && place.is_place()
            && !matches!(&place.kind, ExprKind::Var(x) if !captured(x))
            && self.is_implicit(self.expr_ty(place.id))
            && self.initialises(place, flow).is_none()
    }

    /// §9.4 where `overwrites` holds: `place = value` pushes `let __tN = value;`, then
    /// `let __oldM = replace(&mut place, __tN);`, to `out`, and becomes `destroy __oldM`. A
    /// `value` that is a local is stored as it is.
    fn elaborate_overwrite(
        &mut self,
        e: &mut Expr,
        flow: &mut Flow,
        t: &mut Trace,
        out: &mut Vec<Stmt>,
    ) {
        let span = e.span;
        let ExprKind::Assign(place, mut value) = std::mem::replace(&mut e.kind, ExprKind::Unit)
        else {
            unreachable!("`overwrites` judged an assignment")
        };
        if self.unsafe_depth > 0 {
            let msg = "inside `unsafe { … }` nothing is destroyed implicitly, and this assignment would destroy the place's old value: write `let old = replace(&mut place, value);` and `destroy old`, so the destructions `unsafe` code runs are written in it";
            self.errors
                .push(SurfaceError::new(SRule::Unsafe, span, msg));
        }
        let ty = self.expr_ty(place.id).clone();
        if !matches!(value.kind, ExprKind::Var(_)) {
            let moves_start = t.moves.len();
            self.visit_guarded(&mut value, span, flow, t);
            self.note_never(value.id, flow);
            flow.settle(moves_start);
            let (tmp, tmp_id) = self.bind_temp(*value, ty.clone(), span, out);
            flow.set(tmp_id, true);
            *value = self.mk_expr(ExprKind::Var(tmp), ty.clone(), span);
        }
        let place_ty = Ty::Borrow(Mutability::Mut, Box::new(ty.clone()), None);
        let place = self.mk_expr(ExprKind::Borrow(Mutability::Mut, place), place_ty, span);
        let replace = ExprKind::Call {
            callee: Builtin::Replace.name().to_string(),
            targs: Vec::new(),
            caps: Vec::new(),
            args: vec![place, *value],
        };
        let mut replace = self.mk_expr(replace, ty.clone(), span);
        let moves_start = t.moves.len();
        self.visit_expr(&mut replace, flow, t);
        flow.settle(moves_start);
        self.next_temp += 1;
        let old = format!("__old{}", self.next_temp);
        out.push(Stmt::Let {
            name: old.clone(),
            ty: temp_annotation(&ty, &replace),
            ty_span: span,
            init: replace,
            span,
        });
        let destroy = ExprKind::Destroy {
            caps: None,
            var: old,
        };
        *e = self.mk_expr(destroy, Ty::Unit, span);
    }

    /// Visits `e`, a statement, tail or arm body of the innermost block, as a site for the
    /// guards of the block's implicit slots (§9.6).
    fn visit_guarded(&mut self, e: &mut Expr, origin: Span, flow: &mut Flow, t: &mut Trace) {
        let cands = (self.scopes.last()).map_or_else(Vec::new, |s| s.unwind.clone());
        let site = self.open_site(t, origin, cands);
        self.visit_expr(e, flow, t);
        // Only the right side of an assignment can abort, and Core W has no parenthesised
        // assignment to guard whole.
        let at = match &e.kind {
            ExprKind::Assign(_, rhs) => rhs.id,
            _ => e.id,
        };
        self.close_site(t, site, at, flow);
    }

    /// Elaborates `e`, an expression statement, tail or arm body of the innermost block. §9.4:
    /// `x = rhs` to an owned implicit slot `x` pushes `let __tN = rhs;` to `out`, then
    /// `destroy x;` unless `rhs` moved `x`, and becomes `x = __tN`.
    fn elaborate_stmt(
        &mut self,
        e: &mut Expr,
        flow: &mut Flow,
        t: &mut Trace,
        out: &mut Vec<Stmt>,
    ) {
        let span = e.span;
        if let ExprKind::Assign(place, _) = &e.kind
            && self.overwrites(place, flow)
        {
            return self.elaborate_overwrite(e, flow, t, out);
        }
        let Some(slot_id) = self.reassigned_owned_implicit(e, flow) else {
            self.visit_guarded(e, span, flow, t);
            self.note_never(e.id, flow);
            return;
        };
        let ExprKind::Assign(lhs, mut rhs) = std::mem::replace(&mut e.kind, ExprKind::Unit) else {
            unreachable!("reassigned_owned_implicit matched an assignment")
        };
        let moves_start = t.moves.len();
        self.visit_guarded(&mut rhs, span, flow, t);
        self.note_never(rhs.id, flow);
        flow.settle(moves_start);
        let slot_ty = self.slots[slot_id].ty.clone();
        let (tmp, tmp_id) = self.bind_temp(*rhs, slot_ty.clone(), span, out);
        if flow.dead || flow.get(slot_id) {
            self.push_destroys(&[slot_id], span, out);
        }
        let tmp_var = self.mk_expr(ExprKind::Var(tmp), slot_ty, span);
        *e = self.mk_expr(ExprKind::Assign(lhs, Box::new(tmp_var)), Ty::Unit, span);
        flow.set(tmp_id, false);
        flow.set(slot_id, true);
    }

    fn visit_expr(&mut self, e: &mut Expr, flow: &mut Flow, t: &mut Trace) {
        if self.bind_operands(e) {
            return self.visit_expr(e, flow, t);
        }
        let span = e.span;
        let eid = e.id;
        match &mut e.kind {
            ExprKind::Unit
            | ExprKind::Int(_)
            | ExprKind::IntLit(..)
            | ExprKind::FloatLit(..)
            | ExprKind::Bool(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_)
            | ExprKind::ByteStr(_)
            | ExprKind::Hole(..)
            | ExprKind::Uninit
            | ExprKind::Const(..) => {}

            ExprKind::Var(x) => {
                if x != "self" {
                    self.move_named(x, span, true, flow, t);
                }
            }

            ExprKind::Field(..) => {
                let is_copy = self.is_copy(self.expr_ty(eid));
                self.visit_field_place(e, !is_copy, flow, t);
            }

            ExprKind::Borrow(_, place) | ExprKind::Deref(place, _) => {
                self.visit_place_nonmoving(place, flow, t);
            }

            ExprKind::Assign(lhs, rhs) => {
                let moves_start = t.moves.len();
                self.visit_value(rhs, flow, t);
                flow.settle(moves_start);
                if let Some(id) = Self::place_root_var(lhs).and_then(|x| self.lookup_slot(x)) {
                    self.note_holds(id, rhs);
                }
                if let Some(init) = self.initialises(lhs, flow) {
                    self.note_init(init, flow);
                } else if let ExprKind::Var(x) = &lhs.kind
                    && x != "self"
                    && let Some(id) = self.lookup_slot(x)
                {
                    flow.set(id, true);
                } else {
                    self.visit_place_nonmoving(lhs, flow, t);
                }
            }

            ExprKind::StructLit(_, _, fields) => {
                for f in fields {
                    self.visit_value(&mut f.value, flow, t);
                }
            }
            ExprKind::ArrayLit(es) => {
                for x in es {
                    self.visit_value(x, flow, t);
                }
            }

            // A boxed closure: its body is a closure's; what it captures is copied, or (a `dyn`
            // box) moved into the box where it is written, which owns it while it allocates.
            ExprKind::Dyn { cap, closure, .. } => {
                let ExprKind::Closure {
                    caps, params, body, ..
                } = &mut closure.kind
                else {
                    unreachable!("`dyn` boxes a closure literal")
                };
                let captured: Vec<String> = crate::check::dyn_capture_names(caps, params, body)
                    .into_iter()
                    .map(str::to_string)
                    .collect();
                let targets: Vec<Target> = self.cap_arg_abort_target(cap).into_iter().collect();
                let site = (!targets.is_empty()).then(|| self.open_site(t, span, Vec::new()));
                let moves_start = t.moves.len();
                self.visit_closure(caps, params, &mut [], body, span, flow, t);
                for n in &captured {
                    self.move_named(n, span, true, flow, t);
                }
                match site {
                    Some(site) => self.abort_point(flow, t, &targets, moves_start, site),
                    None => flow.settle(moves_start),
                }
                self.close_point(t, site, eid, flow);
            }
            // `new` owns its operands while it allocates, as a callee owns its arguments.
            ExprKind::New { cap, init, .. } => {
                let targets: Vec<Target> = self.cap_arg_abort_target(cap).into_iter().collect();
                let site = self.visit_call_args(init.exprs_mut(), &targets, span, flow, t);
                self.close_point(t, site, eid, flow);
            }

            ExprKind::Call {
                callee, caps, args, ..
            } => {
                let mut targets = self.call_abort_targets(callee, caps);
                self.callback_arg_targets(args, &mut targets);
                let names_owner = Builtin::from_name(callee).is_some_and(Builtin::names_owner)
                    && matches!(args.first().map(|a| &a.kind), Some(ExprKind::Var(_)));
                let skip = usize::from(names_owner);
                let site = self.visit_call_args(&mut args[skip..], &targets, span, flow, t);
                if !flow.unset.is_empty()
                    && let Some(f) = self.idx.fn_decl(callee)
                {
                    for (a, _) in args.iter().zip(&f.params).filter(|(_, p)| p.out) {
                        if let ExprKind::Borrow(_, x) = &a.kind
                            && let Some(init) = self.initialises(x, flow)
                        {
                            self.note_init(init, flow);
                        }
                    }
                }
                self.close_point(t, site, eid, flow);
            }

            ExprKind::Perform { cap, op, args } => {
                let mut targets: Vec<Target> =
                    self.perform_abort_target(cap, op).into_iter().collect();
                self.callback_arg_targets(args, &mut targets);
                let site = self.visit_call_args(args, &targets, span, flow, t);
                self.close_point(t, site, eid, flow);
            }

            ExprKind::With {
                cap,
                handler,
                caps,
                args,
                body,
                ..
            } => {
                // The handler aborts through its capabilities from its clauses, which run
                // inside the body, and its `finally`, after it: its abort point is the `with`
                // as a whole, recorded with what is owned at its end. Its operands are the
                // handler's from the start; a value in flight from before stays in flight.
                let targets = self.caps_abort_targets(caps);
                let site = (!targets.is_empty()).then(|| self.open_site(t, span, Vec::new()));
                let moves_start = t.moves.len();
                for a in args.iter_mut() {
                    self.visit_value(a, flow, t);
                }
                flow.settle(moves_start);
                let handler: &str = handler;
                let ty = self.expr_ty(eid).clone();
                let deferred = self.defer_exits((handler, args), body, &ty, flow);
                let before = deferred.is_some().then(|| flow.clone());
                let deferred = self.run_deferred(deferred, body, flow, t, |s, body, flow, t| {
                    let (wid, points) = (s.next_with_id, t.points.len());
                    s.with_body(cap, |s, at| s.handler_cap_sig(handler, at), body, flow, t);
                    if flow.dead && ty != Ty::Never {
                        Self::answered(Target::With(wid), &t.points[points..], flow);
                    }
                });
                if let Some(site) = site {
                    self.record_point(flow, t, &targets, moves_start, site);
                }
                let mut at = eid;
                if let (Some(d), Some(before)) = (deferred, before) {
                    at = self.leave_after(e, d, (ty, &before), t);
                }
                if let Some(site) = site {
                    self.close_site(t, site, at, flow);
                }
            }

            ExprKind::Activate { body, .. } => {
                self.elaborate_block(body, flow, t);
            }

            ExprKind::Discard(x) | ExprKind::Forget(x) | ExprKind::Cancel(x) => {
                self.move_named(x, span, false, flow, t);
            }

            ExprKind::Destroy { var, .. } => {
                self.move_named(var, span, false, flow, t);
            }

            ExprKind::Event(x) => {
                let moves_start = t.moves.len();
                self.visit_value(x, flow, t);
                flow.settle(moves_start);
            }

            ExprKind::Binary(_, a, b) => {
                let moves_start = t.moves.len();
                self.visit_value(a, flow, t);
                self.visit_value(b, flow, t);
                flow.settle(moves_start);
            }

            ExprKind::Resume(k, v) => {
                let site = self.open_site(t, span, Vec::new());
                let moves_start = t.moves.len();
                self.visit_value(v, flow, t);
                self.move_named(k, span, true, flow, t);
                self.abort_point(flow, t, &[Target::Boundary], moves_start, site);
                self.close_site(t, site, eid, flow);
            }

            ExprKind::Abort(v) => {
                let site = self.open_site(t, span, Vec::new());
                let moves_start = t.moves.len();
                self.visit_value(v, flow, t);
                self.abort_point(flow, t, &[Target::Boundary], moves_start, site);
                flow.dead = true;
                self.close_site(t, site, eid, flow);
            }

            ExprKind::Block(b) | ExprKind::Within(_, b) => self.elaborate_block(b, flow, t),

            ExprKind::Shield(b) => {
                let outer = self.shield.replace(self.active_withs.len());
                self.elaborate_block(b, flow, t);
                self.shield = outer;
            }

            // Nothing implicit is placed inside: `unsafe` code writes every destruction it runs
            // (§9.8, S-Unsafe).
            ExprKind::Unsafe(b) => {
                self.unsafe_depth += 1;
                self.elaborate_block(b, flow, t);
                self.unsafe_depth -= 1;
            }

            ExprKind::Par { var, n, body, .. } => {
                self.visit_value(n, flow, t);
                self.scopes.push(Scope::default());
                let id = self.declare_slot(var, Ty::Int);
                flow.set(id, true);
                self.elaborate_block_in_current_scope(body, flow, t);
                self.pop_scope();
            }

            // The guard an answering clause's body has (surface.md §3), where no abort crosses
            // it: written, its `cancel` would hold the clause's frame to an unwinding that never
            // comes (R-FrameAlloc).
            ExprKind::OnAbort(inner, Guard::Block(gb))
                if answered(gb) && !self.may_abort(inner) =>
            {
                let inner = take_expr(inner);
                *e = inner;
                self.visit_expr(e, flow, t);
            }

            ExprKind::OnAbort(inner, guard) => {
                // The slots a written guard moves are its to destroy at every abort it runs
                // at, so no implicit guard of `inner` destroys them again (§9.6).
                let mut taken = Vec::new();
                match guard {
                    Guard::Block(gb) => {
                        let mut gflow = Flow {
                            inflight: Vec::new(),
                            ..flow.clone()
                        };
                        self.traced(|s, gt| {
                            s.elaborate_block(gb, &mut gflow, gt);
                            taken.extend(gt.moves.iter().map(|m| m.slot));
                        });
                    }
                    Guard::Canonical(x, at) => {
                        taken.extend(self.lookup_slot(x));
                        let (x, at) = (x.clone(), *at);
                        if let Some(written) = self.boxed_shorthand(&x, at) {
                            *guard = written;
                        }
                    }
                }
                let points = t.points.len();
                self.visit_value(inner, flow, t);
                for p in &mut t.points[points..] {
                    for &y in &taken {
                        if let Some(o) = p.owned.get_mut(y) {
                            *o = false;
                        }
                    }
                }
            }

            ExprKind::Closure {
                caps,
                params,
                body,
                moves,
                ..
            } => {
                self.visit_closure(caps, params, moves, body, span, flow, t);
            }

            ExprKind::If(cond, then_b, else_b) => {
                self.visit_value(cond, flow, t);
                let outer_slots = self.slots.len();
                let mut f_then = flow.clone();
                let mut f_else = std::mem::take(flow);
                self.elaborate_block(then_b, &mut f_then, t);
                self.elaborate_block(else_b, &mut f_else, t);
                let joins = self.join_moves(outer_slots, e.span, [&f_then, &f_else]);
                for (b, f) in [(then_b, &mut f_then), (else_b, &mut f_else)] {
                    let here = Self::owned_of(&joins, f);
                    self.append_destroys_to_block(b, &here);
                }
                *flow = Self::join_flows(&[f_then, f_else]);
            }

            ExprKind::Match {
                mode,
                scrutinee,
                arms,
            } => {
                if *mode != MatchMode::Value {
                    self.visit_place_nonmoving(scrutinee, flow, t);
                } else {
                    // The arms take the scrutinee apart: its payloads bind to their slots.
                    let moves_start = t.moves.len();
                    self.visit_value(scrutinee, flow, t);
                    flow.settle(moves_start);
                }
                let scrut_ty = self.expr_ty(scrutinee.id).clone();
                let outer_slots = self.slots.len();
                let mut arm_flows = Vec::with_capacity(arms.len());
                for arm in arms.iter_mut() {
                    let mut aflow = flow.clone();
                    self.elaborate_match_arm(arm, *mode, &scrut_ty, &mut aflow, t);
                    arm_flows.push(aflow);
                }
                let joins = self.join_moves(outer_slots, e.span, &arm_flows);
                for (arm, f) in arms.iter_mut().zip(&mut arm_flows) {
                    let here = Self::owned_of(&joins, f);
                    if !here.is_empty() {
                        self.ensure_arm_block(&mut arm.body);
                        if let ExprKind::Block(b) = &mut arm.body.kind {
                            self.append_destroys_to_block(b, &here);
                        }
                    }
                }
                if arm_flows.is_empty() {
                    flow.dead = true;
                } else {
                    *flow = Self::join_flows(&arm_flows);
                }
            }

            ExprKind::Loop(label, body) => {
                self.visit_loop(label.clone(), body, flow, t);
            }

            ExprKind::Return(_) | ExprKind::Break(..) | ExprKind::Continue(_) => {
                self.visit_exit(e, flow, t);
            }

            ExprKind::Reflect(_) => {}

            // A reflected field is a field: reading it moves the whole slot unless copy.
            ExprKind::ReflectField(base, _) => {
                let moving = !self.is_copy(self.expr_ty(eid));
                if !base.is_place() {
                    self.visit_value(base, flow, t);
                } else if moving
                    && let Some(root_name) = Self::place_root_var(base)
                    && root_name != "self"
                {
                    self.move_named(root_name, span, true, flow, t);
                }
            }

            ExprKind::WithCanon {
                cap,
                effect,
                caps,
                body,
                ..
            } => {
                // Its clauses abort through the row capabilities it is given, as a handler's
                // (core.md R-Canon clause 4): the installation is an abort point as a whole.
                let targets = self.caps_abort_targets(caps);
                let site = (!targets.is_empty()).then(|| self.open_site(t, span, Vec::new()));
                let moves_start = t.moves.len();
                let effect: &str = effect;
                let sig = |s: &Self, target| CapSig {
                    target,
                    effect: effect.into(),
                    args: Rc::new([]),
                    kinds: s.op_kinds(effect, std::iter::empty()),
                };
                self.with_body(cap, sig, body, flow, t);
                if let Some(site) = site {
                    self.record_point(flow, t, &targets, moves_start, site);
                    self.close_site(t, site, eid, flow);
                }
            }

            ExprKind::FieldLoop { body, .. } => self.visit_counted(None, None, body, flow, t),

            ExprKind::For {
                label,
                var,
                lo,
                hi,
                body,
                ..
            } => {
                self.visit_value(lo, flow, t);
                self.visit_value(hi, flow, t);
                let binder = Some(var.as_str());
                self.visit_counted(label.clone(), binder, body, flow, t);
            }

            ExprKind::VariantMatch {
                mutability,
                scrutinee,
                binder,
                then,
                otherwise,
                ..
            } => {
                self.visit_place_nonmoving(scrutinee, flow, t);
                let scrut_ty = self.expr_ty(scrutinee.id).clone();
                let borrow = Ty::Borrow(*mutability, Box::new(scrut_ty), None);
                let outer_slots = self.slots.len();
                let mut bodies = [take_expr(then), take_expr(otherwise)];
                let binders = [
                    (binder.iter())
                        .map(|(p, _)| (p.clone(), borrow.clone()))
                        .collect(),
                    Vec::new(),
                ];
                let mut arm_flows = Vec::with_capacity(2);
                for (body, bs) in bodies.iter_mut().zip(binders) {
                    let mut aflow = flow.clone();
                    self.elaborate_arm_body(body, bs, &mut aflow, t);
                    arm_flows.push(aflow);
                }
                let joins = self.join_moves(outer_slots, e.span, &arm_flows);
                for (body, f) in bodies.iter_mut().zip(&mut arm_flows) {
                    let here = Self::owned_of(&joins, f);
                    if !here.is_empty() {
                        self.ensure_arm_block(body);
                        if let ExprKind::Block(b) = &mut body.kind {
                            self.append_destroys_to_block(b, &here);
                        }
                    }
                }
                let [a, b] = bodies;
                **then = a;
                **otherwise = b;
                *flow = Self::join_flows(&arm_flows);
            }

            // A reflected literal's field expression runs once per field, and no exit targets
            // it: its value is the literal's, as a struct literal's operands are.
            ExprKind::ReflectLit { clause, .. } => {
                if let Some(FieldClause { value, .. }) = clause {
                    let mut body_flow = flow.clone();
                    self.elaborate_block(value, &mut body_flow, t);
                    *flow = Self::join_flows(&[flow.clone(), body_flow]);
                }
            }

            ExprKind::ReflectMatch {
                mutability,
                scrutinee,
                binder,
                arm,
                ..
            } => {
                self.visit_place_nonmoving(scrutinee, flow, t);
                let scrut_ty = self.expr_ty(scrutinee.id).clone();
                let borrow = Ty::Borrow(*mutability, Box::new(scrut_ty), None);
                let bs = (binder.iter())
                    .map(|(p, _)| (p.clone(), borrow.clone()))
                    .collect();
                self.elaborate_arm_body(arm, bs, flow, t);
            }
        }
    }

    /// §9.7: operands run in order, each value its own once evaluated, as in Rust. Where an
    /// operand of `e` (a struct or array literal's, a call's, a perform's, a `new`'s, a `with`'s
    /// handler's) may abort past `e` after an earlier one holds an implicit value, the operands
    /// up to the last such one are bound first, `{ let __tN = a; …; e }` with `__tN` for `a`, so
    /// rule 6 guards each value at the aborts after it. So are the operands up to the last that
    /// may exit (`return`, `break`, `continue`, a `?`'s error exit) after an earlier operand
    /// holds such a value, which the exit then destroys (rule 3), or borrows a place, which the
    /// exit may destroy or consume while that borrow is in flight: `f.write(b, f.size()?)` is
    /// `{ let __t1 = b; let __t2 = f.size()?; f.write(__t1, __t2) }`.
    /// A borrow of a place, a literal and a closure stay where they are: evaluating them later
    /// observes nothing. So do an `&mut` a local holds that is never re-pointed, `&mut *m` as an
    /// operand (R-Loan clause 14), and an operand bound already (`order::is_bound`), whose own
    /// slot an exit drops in its turn. `true` when `e` was rewritten.
    fn bind_operands(&mut self, e: &mut Expr) -> bool {
        if self.unsafe_depth > 0 {
            return false;
        }
        let ops: Vec<&mut Expr> = match &mut e.kind {
            ExprKind::StructLit(_, _, fields) => fields.iter_mut().map(|f| &mut f.value).collect(),
            ExprKind::ArrayLit(es) => es.iter_mut().collect(),
            ExprKind::Call { callee, args, .. } => {
                let names_owner = Builtin::from_name(callee).is_some_and(Builtin::names_owner)
                    && matches!(args.first().map(|a| &a.kind), Some(ExprKind::Var(_)));
                args.iter_mut().skip(usize::from(names_owner)).collect()
            }
            ExprKind::Perform { args, .. } | ExprKind::With { args, .. } => {
                args.iter_mut().collect()
            }
            ExprKind::New { init, .. } => init.exprs_mut().collect(),
            _ => return false,
        };
        let mut held = false;
        // An earlier operand borrows a place, which an exit in a later one may end (rule 3's
        // destroy, an error exit's consumer) while the borrow is in flight.
        let mut borrowed = false;
        let mut last = None;
        for (i, op) in ops.iter().enumerate() {
            // A closure literal's evaluation cannot abort: its body's aborts are its caller's.
            if held && !matches!(op.kind, ExprKind::Closure { .. }) {
                let mut out = Vec::new();
                self.outer_targets(Child::Expr(op), &mut Vec::new(), &mut out);
                if !out.is_empty() {
                    last = Some(i);
                }
            }
            if (held || borrowed) && has_exit(Child::Expr(op)) {
                last = Some(i);
            }
            let ty = self.expr_ty(op.id);
            held |= self.is_implicit(ty) || self.canon_consumer(ty).is_some();
            borrowed |= matches!(&op.kind, ExprKind::Borrow(_, p) if p.is_place());
        }
        let Some(last) = last else {
            return false;
        };
        let mut stmts = Vec::new();
        for op in ops.into_iter().take(last + 1) {
            let stays = matches!(
                op.kind,
                ExprKind::Unit
                    | ExprKind::Int(_)
                    | ExprKind::IntLit(..)
                    | ExprKind::FloatLit(..)
                    | ExprKind::Bool(_)
                    | ExprKind::Char(_)
                    | ExprKind::Str(_)
                    | ExprKind::ByteStr(_)
                    | ExprKind::Const(..)
                    | ExprKind::Closure { .. }
            ) || matches!(&op.kind, ExprKind::Borrow(_, p) if p.is_place())
                || matches!(&op.kind, ExprKind::Var(x) if order::is_bound(x)
                    || !self.assigned.contains(x)
                        && matches!(self.expr_ty(op.id), Ty::Borrow(Mutability::Mut, ..)));
            if stays {
                continue;
            }
            let (span, ty) = (op.span, self.expr_ty(op.id).clone());
            let tmp = self.fresh_temp();
            let var = self.mk_expr(ExprKind::Var(tmp.clone()), ty.clone(), span);
            let init = std::mem::replace(op, var);
            stmts.push(Stmt::Let {
                name: tmp,
                ty: temp_annotation(&ty, &init),
                ty_span: span,
                init,
                span,
            });
        }
        let (span, ty) = (e.span, self.expr_ty(e.id).clone());
        let inner = take_expr(e);
        let blk = Block {
            stmts,
            tail: Some(Box::new(inner)),
            span,
            end: span,
            id: self.ids.block(),
        };
        *e = self.mk_expr(ExprKind::Block(blk), ty, span);
        true
    }

    /// Visits `e`, an operand: code after it is unreachable when it has type `!`.
    fn visit_value(&mut self, e: &mut Expr, flow: &mut Flow, t: &mut Trace) {
        self.visit_expr(e, flow, t);
        self.note_never(e.id, flow);
    }

    /// A `with` body that binds `cap` as `sig` makes for its own abort target.
    fn with_body(
        &mut self,
        cap: &str,
        sig: impl FnOnce(&Self, Target) -> CapSig,
        body: &mut Block,
        flow: &mut Flow,
        t: &mut Trace,
    ) {
        let wid = self.next_with_id;
        self.next_with_id += 1;
        let sig = sig(self, Target::With(wid));
        self.cap_scopes.push(vec![(cap.to_string(), sig)]);
        self.active_withs.push(wid);
        self.elaborate_block(body, flow, t);
        self.active_withs.pop();
        self.cap_scopes.pop();
    }

    /// A `with` whose body never ends and whose type is no `!` ends where a clause gives it a
    /// value: `flow` owns after it what each of `points`, its body's, that aborts to it
    /// (`target`) owned.
    fn answered(target: Target, points: &[PointRec], flow: &mut Flow) {
        let mut left = points.iter().filter(|p| p.targets.contains(&target));
        let Some(first) = left.next() else { return };
        let mut owned = first.owned.clone();
        for p in left {
            for (o, q) in owned.iter_mut().zip(&p.owned) {
                *o &= q;
            }
        }
        flow.owned = owned;
        flow.dead = false;
    }

    fn visit_field_place(&mut self, e: &mut Expr, moving: bool, flow: &mut Flow, t: &mut Trace) {
        let span = e.span;
        let ExprKind::Field(base, _) = &mut e.kind else {
            return;
        };
        if !base.is_place() {
            self.visit_value(base, flow, t);
            return;
        }
        if !moving {
            return;
        }
        match Self::place_root_var(base) {
            // A field of `self` moves out whole or not at all (W-Move).
            Some("self") => {
                if let ExprKind::Field(b, f) = &e.kind
                    && matches!(b.kind, ExprKind::Var(_))
                {
                    self.move_named(&format!("self.{f}"), span, true, flow, t);
                }
            }
            Some(root) => self.move_named(root, span, true, flow, t),
            None => {}
        }
    }

    fn place_root_var(e: &Expr) -> Option<&str> {
        match &e.kind {
            ExprKind::Var(x) => Some(x),
            ExprKind::Field(b, _) => Self::place_root_var(b),
            _ => None,
        }
    }

    fn visit_place_nonmoving(&mut self, e: &mut Expr, flow: &mut Flow, t: &mut Trace) {
        match &mut e.kind {
            ExprKind::Var(_) => {}
            ExprKind::Field(b, _) | ExprKind::Deref(b, _) => {
                if b.is_place() {
                    self.visit_place_nonmoving(b, flow, t);
                } else {
                    self.visit_expr(b, flow, t);
                }
            }
            _ => self.visit_expr(e, flow, t),
        }
    }

    /// Visits a call's operands, then the call as an abort point when `targets` is not empty;
    /// returns its site, which the caller closes.
    fn visit_call_args<'e>(
        &mut self,
        args: impl IntoIterator<Item = &'e mut Expr>,
        targets: &[Target],
        span: Span,
        flow: &mut Flow,
        t: &mut Trace,
    ) -> Option<usize> {
        let site = (!targets.is_empty()).then(|| self.open_site(t, span, Vec::new()));
        let moves_start = t.moves.len();
        for a in args {
            self.visit_value(a, flow, t);
        }
        match site {
            Some(site) => self.abort_point(flow, t, targets, moves_start, site),
            None => flow.settle(moves_start),
        }
        site
    }

    /// A closure literal; `moves` is its `move(…)` list (R-Held clause 4): each listed outer
    /// slot moves into the literal, and is a slot of the body's own, destroyed where the body
    /// leaves it owned. One that needs an implicit drop and carries no guard gets
    /// `on_abort { destroy x }`, run if the task is cancelled before it starts (clause 9).
    #[allow(clippy::too_many_arguments)]
    fn visit_closure(
        &mut self,
        caps: &[CapParam],
        params: &[Param],
        moves: &mut [Moved],
        body: &mut Block,
        span: Span,
        flow: &mut Flow,
        t: &mut Trace,
    ) {
        let mut moved_tys = Vec::with_capacity(moves.len());
        for m in moves.iter() {
            let outer = self.lookup_slot(&m.name);
            moved_tys.push(outer.map(|id| self.slots[id].ty.clone()));
            if let Some(id) = outer {
                self.record_move(id, m.span, false, flow, t);
            }
        }
        let outer_slot_len = self.slots.len();
        let saved_body_scope = self.body_scope;
        let saved_captured = std::mem::replace(&mut self.captured, outer_slot_len);
        let saved_loops = std::mem::take(&mut self.loops);
        let saved_withs = std::mem::take(&mut self.active_withs);
        let saved_shield = self.shield.take();
        // A closure's body is not the `unsafe` code it is written in: Core W checks it where it
        // is called, outside every `unsafe` block, and so does its move list's guards.
        let saved_unsafe = std::mem::replace(&mut self.unsafe_depth, 0);

        // Any capability captured from outside or bound on the closure targets the closure's
        // boundary: each name once, as `lookup_cap` finds it (copying every scope whole would
        // double the scopes per nested closure). An enclosing closure's such scope holds every
        // name visible where it was pushed, so the scopes below it are not read.
        let mut seen = HashSet::new();
        let mut remapped_caps: Vec<(String, CapSig)> = (self.cap_scopes)
            .visible_from(self.closure_caps)
            .rev()
            .filter(|(n, _)| seen.insert(n.as_str()))
            .map(|(n, sig)| {
                let sig = CapSig {
                    target: Target::Boundary,
                    effect: sig.effect.clone(),
                    args: sig.args.clone(),
                    kinds: sig.kinds.clone(),
                };
                (n.clone(), sig)
            })
            .collect();
        remapped_caps.reverse();
        let saved_closure_caps = std::mem::replace(&mut self.closure_caps, self.cap_scopes.len());
        self.cap_scopes.push(remapped_caps);
        self.push_cap_params(caps, Target::Boundary);

        self.body_scope = self.scopes.len();
        self.push_param_scope(params);
        let moved_slots: Vec<Option<usize>> = (moves.iter().zip(moved_tys))
            .map(|(m, ty)| ty.map(|ty| self.declare_slot(&m.name, ty)))
            .collect();

        let mut cflow = Flow {
            inflight: Vec::new(),
            ..flow.clone()
        };
        cflow
            .owned
            .resize(self.slots.len().max(cflow.owned.len()), true);
        let mut ct = Trace::default();
        for &id in moved_slots.iter().flatten() {
            cflow.set(id, true);
        }
        for (m, &id) in moves.iter_mut().zip(&moved_slots) {
            let (Some(id), mspan) = (id, m.span) else {
                continue;
            };
            match &mut m.guard {
                Some(Guard::Block(gb)) => {
                    let mut gflow = Flow {
                        inflight: Vec::new(),
                        ..cflow.clone()
                    };
                    self.traced(|s, gt| s.elaborate_block(gb, &mut gflow, gt));
                }
                Some(Guard::Canonical(x, at)) => {
                    let (x, at) = (x.clone(), *at);
                    if let Some(written) = self.boxed_shorthand(&x, at) {
                        m.guard = Some(written);
                    }
                }
                None if self.slots[id].canon.is_some() => {
                    let written = self.boxed_shorthand(&m.name, mspan);
                    let shorthand = || Guard::Canonical(m.name.clone(), mspan);
                    m.guard = Some(written.unwrap_or_else(shorthand));
                }
                None if self.slots[id].implicit => {
                    let mut stmts = Vec::new();
                    self.push_destroys(&[id], mspan, &mut stmts);
                    m.guard = Some(Guard::Block(Block {
                        stmts,
                        tail: None,
                        span: mspan,
                        end: mspan,
                        id: self.ids.block(),
                    }));
                }
                None => {}
            }
        }
        self.elaborate_block_in_current_scope(body, &mut cflow, &mut ct);
        self.place_trace(&ct);

        self.pop_scope();
        self.cap_scopes.pop();
        self.cap_scopes.pop();
        self.closure_caps = saved_closure_caps;
        self.body_scope = saved_body_scope;
        self.captured = saved_captured;
        self.loops = saved_loops;
        self.active_withs = saved_withs;
        self.shield = saved_shield;
        self.unsafe_depth = saved_unsafe;

        // A closure whose body moves an outer slot moves it where the closure is written (§9):
        // the closure value carries it.
        let mut moved_outer = BTreeSet::new();
        for m in ct.moves {
            if m.slot < outer_slot_len && moved_outer.insert(m.slot) {
                self.record_move(m.slot, span, true, flow, t);
            }
        }
    }
}

/// Whether `n` may leave by a `return`, `break` or `continue` written in it; a closure's are
/// its body's own.
fn has_exit(n: Child<'_>) -> bool {
    if let Child::Expr(e) = n {
        match e.kind {
            ExprKind::Return(_) | ExprKind::Break(..) | ExprKind::Continue(_) => return true,
            ExprKind::Closure { .. } => return false,
            _ => {}
        }
    }
    let mut found = false;
    n.children(|c| found = found || has_exit(c));
    found
}

/// The type a temporary of type `ty` bound to `init` is annotated with: its own where it holds
/// a homed type whose home Core W would fill otherwise (surface.md §8 "Annotation in Core W"),
/// so a literal in it takes that home (core.md R-Home clause 10); none where `ty` names an
/// owner `init` binds, which is out of scope at the temporary.
fn temp_annotation(ty: &Ty, init: &Expr) -> Option<Ty> {
    if !needs_homed_let_annotation(ty) {
        return None;
    }
    let mut regions = Vec::new();
    ty.regions(&mut regions);
    (!binds_any(Child::Expr(init), &regions)).then(|| ty.clone())
}

/// Whether a `let` in `n` binds one of `names`.
fn binds_any(n: Child<'_>, names: &[String]) -> bool {
    if let Child::Block(b) = n
        && (b.stmts.iter()).any(|s| matches!(s, Stmt::Let { name, .. } if names.contains(name)))
    {
        return true;
    }
    let mut found = false;
    n.children(|c| found = found || binds_any(c, names));
    found
}

/// The clause's own code in `body`, an answering clause's as `BodyLowerer::answer_op` writes it:
/// the block whose value answers the op, in the loop its `return`s leave where it has any.
fn answering(body: &Block) -> Option<&Block> {
    let [Stmt::Let { init, .. }] = &body.stmts[..] else {
        return None;
    };
    let mut e = init;
    if let ExprKind::OnAbort(inner, Guard::Block(g)) = &e.kind
        && answered(g)
    {
        e = inner;
    }
    if let ExprKind::Loop(_, b) = &e.kind
        && let Some(tail) = &b.tail
        && let ExprKind::Break(_, Some(v)) = &tail.kind
    {
        e = v;
    }
    match &e.kind {
        ExprKind::Block(b) => Some(b),
        _ => None,
    }
}

/// Writes an elaborated answering clause's block that is one expression as that expression, as a
/// hand would.
fn lone_answer(body: &mut Block) {
    let [Stmt::Let { init, .. }] = &mut body.stmts[..] else {
        return;
    };
    // Matched before it is borrowed: stable's borrow checker holds `init` past a failed `let`.
    let guarded = matches!(&init.kind, ExprKind::OnAbort(_, Guard::Block(g)) if answered(g));
    let e = match &mut init.kind {
        ExprKind::OnAbort(inner, _) if guarded => &mut **inner,
        _ => init,
    };
    if let ExprKind::Block(b) = &mut e.kind
        && b.stmts.is_empty()
        && let Some(tail) = b.tail.take()
    {
        *e = *tail;
    }
}

/// Whether `guard` is the `cancel` an answering clause guards its body with
/// (`BodyLowerer::answer_op`).
fn answered(guard: &Block) -> bool {
    matches!(&guard.stmts[..], [Stmt::Expr(e)]
        if matches!(&e.kind, ExprKind::Cancel(k) if k.starts_with(ANSWERED)))
}

/// Moves `e` out, leaving a placeholder the caller overwrites.
fn take_expr(e: &mut Expr) -> Expr {
    let span = e.span;
    let placeholder = Expr {
        kind: ExprKind::Unit,
        span,
        id: ExprId::default(),
    };
    std::mem::replace(e, placeholder)
}

#[cfg(test)]
mod tests;
