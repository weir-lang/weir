//! Expression and statement lowering, desugarings, and local bidirectional type inference (surface.md §5, §7, §8).

mod apply;
mod arith;
mod array;
mod builtins;
mod calls;
mod compare;
mod construct;
mod control;
mod discard;
mod finalize;
mod interp;
mod matches;
mod named_closure;
mod names;
mod raw;
mod reflect;
mod resolve;
pub(super) mod route;
mod simd;
mod types;
mod views;

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::super::nav::Target;
use super::super::{EditFix, Exposure, RowEnd, SRule, SurfaceError, read::ast};
use super::Output;
use super::caps::{CapEntry, CapScope, Moved};
use super::closure;
use super::env::report::Mark;
use super::env::{Env, Instance, Made, builtin_type, is_expr_form, ty_head};
use super::infer::{InferTable, Snapshot};
use super::ity::{ICapParam, ITy, subst_ty_to_ity};
use super::ty::{TpNames, TyScope, lower_bound_expr, lower_ty};
use super::unused::{BinderId, Bits};
use crate::syntax::{
    AMBIENT, ANSWERED, ArrayOp, Block, BlockId, Builtin, CapArg, CapArgKind, CapParam, ChildMut,
    Destr, Expr, ExprId, ExprKind, GenOp, Guard, IntTy, ItemId, ItemNodes, Kind, MAX_NESTING,
    Mutability, Param, SELF_PARAM, Span, Stmt, Ty, TypeParam,
};
use arith::{Deferred, compound_op};
use construct::PendingAlloc;
use control::ForSource;
use types::View;

/// How a place is used, the one parameter of its lowering (`lower_place`): each index step on
/// its path takes its container as the use needs (surface.md §10).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum PlaceUse {
    /// Read: copied or moved out, or a receiver its method takes by value.
    Read,
    /// Borrowed: written `&p` or `&mut p`, or a method's `&self` or `&mut self` receiver.
    Borrow(Mutability),
    /// Assigned, `p = x` or `p op= x`.
    Assign,
}

impl PlaceUse {
    /// Whether the use writes the place, so an index step on its path takes its container `&mut`.
    fn exclusive(self) -> bool {
        matches!(self, PlaceUse::Borrow(Mutability::Mut) | PlaceUse::Assign)
    }
}

/// The receiver whose use `recv_use` is finding, and the use the call it resolves makes of it
/// (`adapt_method_receiver` records it).
struct RecvProbe {
    recv: *const ast::Expr,
    found: PlaceUse,
}

/// A fact a look at an expression found while its type held no unsolved variable, which no later
/// inference changes (`BodyLowerer::seen`).
#[derive(Clone)]
enum Seen {
    /// The view an index or a field of it takes (`view_of`).
    View(View),
    /// What it is as an index receiver (`index_recv`).
    IndexRecv(calls::IndexRecv),
    /// The use its method makes of it as a receiver (`recv_use`). A receiver is that of the one
    /// call that writes it, so one fact of each kind answers every look at it.
    Use(PlaceUse),
    /// It is the value of the body of a `with` of an executor (`with_value`).
    BodyValue,
}

/// The array literal of the bytes `b`, at `span`.
fn byte_array(b: &[u8], span: Span) -> ast::Expr {
    let byte = |&b: &u8| ast::Expr {
        kind: ast::ExprKind::Byte(b),
        span,
    };
    ast::Expr {
        kind: ast::ExprKind::ArrayList(b.iter().map(byte).collect()),
        span,
    }
}

/// Whether `e` stands for no expression the program wrote, so neither claims its span nor is
/// marked (`nested`): a call the sugar builds (`Prim`), an operand lowered already (`Lowered`),
/// or an adapter wrapping an operand (`&mut x` a method call passes, `x[..]` a routed call views,
/// the `&view` at an f-string hole), whose first operand is not strictly inside its span, as
/// every written operand is. The auto-ref of a range receiver (`&a[1..]` of `a[1..].len()`) is
/// the written range's own lowering (`lower_index_borrow`), so it stands for it.
fn synthesized(e: &ast::Expr) -> bool {
    let operand = match &e.kind {
        ast::ExprKind::Prim(..) | ast::ExprKind::Lowered(_) => return true,
        ast::ExprKind::Borrow(_, x)
            if matches!(
                &x.kind,
                ast::ExprKind::Index {
                    index: ast::IndexArg::Range { .. },
                    ..
                }
            ) =>
        {
            return false;
        }
        ast::ExprKind::Borrow(_, x)
        | ast::ExprKind::Unary(_, x)
        | ast::ExprKind::Field(x, _)
        | ast::ExprKind::AsIndex(x)
        | ast::ExprKind::Index { base: x, .. }
        | ast::ExprKind::MethodCall { recv: x, .. } => x,
        _ => return false,
    };
    let (o, s) = (operand.span, e.span);
    let inside = (o.file, o.item) == (s.file, s.item) && s.lo <= o.lo && o.hi <= s.hi;
    !inside || o == s
}

/// What identifies an expression to `seen`, with no tree compared or cloned: its span and kind,
/// the spans of its operands and its own word (a name, a field, a method, an operator, a borrow's
/// mutability, a range's bounds) hashed, which tell apart two expressions of one kind an
/// elaboration builds at one span (`**p` over `*p`, `v[__b1]` beside `v[i]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(in crate::surface::lower) struct SeenKey {
    span: Span,
    kind: std::mem::Discriminant<ast::ExprKind>,
    parts: [Span; 2],
    word: u64,
}

impl SeenKey {
    /// `e`'s key; none for an operand lowered already (`Lowered`), which a look would consume.
    pub(in crate::surface::lower) fn of(e: &ast::Expr) -> Option<SeenKey> {
        use std::hash::{Hash, Hasher};
        let mut word = std::hash::DefaultHasher::new();
        let none = Span::default();
        let parts = match &e.kind {
            ast::ExprKind::Lowered(_) => return None,
            ast::ExprKind::Name(id) => {
                id.name.hash(&mut word);
                [none, none]
            }
            ast::ExprKind::Field(b, f) => {
                f.name.hash(&mut word);
                [b.span, f.span]
            }
            ast::ExprKind::Unary(op, b) => {
                std::mem::discriminant(op).hash(&mut word);
                [b.span, none]
            }
            ast::ExprKind::Borrow(m, b) => {
                m.hash(&mut word);
                [b.span, none]
            }
            ast::ExprKind::Index { base, index } => match index {
                ast::IndexArg::Elem(i) => [base.span, i.span],
                ast::IndexArg::Range { lo, hi } => {
                    (lo.as_ref().map(|x| x.span)).hash(&mut word);
                    (hi.as_ref().map(|x| x.span)).hash(&mut word);
                    [base.span, none]
                }
            },
            ast::ExprKind::MethodCall { recv, method, .. } => {
                method.name.hash(&mut word);
                [recv.span, method.span]
            }
            _ => [none, none],
        };
        Some(SeenKey {
            span: e.span,
            kind: std::mem::discriminant(&e.kind),
            parts,
            word: word.finish(),
        })
    }
}

/// Whether place `e` has an index step on its path: `e` is `p[i]`, or a field or a deref of such
/// a place.
fn indexed_place(e: &ast::Expr) -> bool {
    match &e.kind {
        ast::ExprKind::Index { .. } => true,
        ast::ExprKind::Field(b, _) | ast::ExprKind::Unary(ast::UnOp::Deref, b) => indexed_place(b),
        _ => false,
    }
}

#[derive(Clone)]
struct LoopInfo {
    /// The loop's label and the name the navigation index declares it by (`Target::Label`).
    label: Option<(String, Span)>,
    break_ty: ITy,
    /// Whether a `break` leaves it with a value, or with none: it ends, whatever is known of
    /// `break_ty` by then.
    broken: bool,
    /// The one round the tests of a condition's `let` chain share its `else` by
    /// (`ast::ELSE`): a `break` or `continue` with no label means a loop around it.
    shared_else: bool,
    /// The Core W label a `break` or `continue` with none written leaves it by, from inside
    /// such a round.
    named: Option<String>,
}

impl LoopInfo {
    /// The label its Core W loop is written with.
    fn core_label(&self) -> Option<String> {
        (self.label.as_ref())
            .map(|(l, _)| l.clone())
            .or_else(|| self.named.clone())
    }
}

/// A `comptime for` binder in scope (W-FieldLoop).
#[derive(Clone)]
struct ReflectBinder {
    name: String,
    at: Span,
    /// A field binder, which also names its field's type; else a variant binder.
    field: bool,
    /// The traits whose canonical impls a field binder's type takes, per field (R-Reflect):
    /// its domain's `reflect(B̄)`; `None` (every trait) for a concrete domain.
    traits: Option<Vec<String>>,
    /// The reflected type the binder ranges over (a literal `[v] { … }` builds one).
    of: ITy,
}

impl ReflectBinder {
    /// What the binder is in the navigation index: a field binder names a type.
    fn target(&self) -> Target {
        if self.field {
            Target::TypeParam(self.at)
        } else {
            Target::Local(self.at)
        }
    }
}

/// A local in scope: its type, its binder (none for one lowering bound), its Core W name, and
/// the id its uses are recorded by when its file is judged (`unused::Uses`).
#[derive(Clone)]
pub struct Local {
    ty: ITy,
    at: Option<Span>,
    core: String,
    id: Option<BinderId>,
    /// The literal a `let` bound to it.
    closure: Option<Rc<named_closure::NamedClosure>>,
}

/// The Core W name of the innermost of `locals` named `name`, else `name`.
fn local_core_name(locals: &[HashMap<String, Local>], name: &str) -> String {
    (locals.iter().rev().find_map(|s| s.get(name)))
        .map_or_else(|| name.to_string(), |l| l.core.clone())
}

/// The Core W name of region `name`: that of the binder of an `Alloc` or `Free` handler, which
/// names the region it serves (`BodyLowerer::unshadowed_cap`), else its own.
fn region_core_name(locals: &[HashMap<String, Local>], caps: &CapScope, name: &str) -> String {
    let is_local = locals.iter().any(|s| s.contains_key(name));
    (caps.lookup_by_name(name).filter(|_| !is_local))
        .map(|c| c.arg_kind.to_string())
        .filter(|core| caps.passed_as(core).and_then(|c| c.region.as_ref()) == Some(core))
        .unwrap_or_else(|| name.to_string())
}

/// The names a parameter list `names` binds more than once, which W-Name reports.
pub fn listed_twice<'n>(names: impl Iterator<Item = &'n str>) -> Vec<&'n str> {
    let (mut seen, mut twice) = (Vec::new(), Vec::new());
    for n in names {
        match seen.contains(&n) {
            true => twice.push(n),
            false => seen.push(n),
        }
    }
    twice
}

/// Makes each `return` of the body under `n` a `break` of loop `label`, the same expression, so
/// that a `?`'s stays an error exit. A closure's own are its own. `looped`: whether a loop of
/// the body is around `n`.
fn returns_to_break(n: ChildMut<'_>, label: &str, looped: bool, exits: &mut Exits) {
    match n {
        ChildMut::Expr(e) => {
            match &mut e.kind {
                ExprKind::Return(v) => {
                    let v = v.take();
                    let at = (v.as_ref()).map_or((None, e.span), |v| (Some(v.id), v.span));
                    exits.early.push(at);
                    e.kind = ExprKind::Break(Some(label.to_string()), v);
                }
                ExprKind::Break(None, _) if !looped => exits.stray.push(("break", e.span)),
                ExprKind::Continue(None) if !looped => exits.stray.push(("continue", e.span)),
                _ => {}
            }
            let is_loop = matches!(
                e.kind,
                ExprKind::Loop(..) | ExprKind::For { .. } | ExprKind::FieldLoop { .. }
            );
            if !matches!(e.kind, ExprKind::Closure { .. }) {
                ChildMut::Expr(e).children(|c| {
                    let looped = looped || is_loop && matches!(c, ChildMut::Block(_));
                    returns_to_break(c, label, looped, exits);
                });
            }
        }
        ChildMut::Block(b) => {
            ChildMut::Block(b).children(|c| returns_to_break(c, label, looped, exits));
        }
    }
}

/// The exits of an answering clause's body (`returns_to_break`).
#[derive(Default)]
struct Exits {
    /// The value of each `return`, or the `return` that has none.
    early: Vec<(Option<ExprId>, Span)>,
    /// Each `break` and `continue` outside every loop, which a loop put around the body would
    /// take.
    stray: Vec<(&'static str, Span)>,
}

#[derive(Clone)]
struct ClauseContext {
    /// The handler's Core W name: the owner of the `self.field` references in its clauses.
    handler: String,
    fields: Vec<Param>,
    answer_ty: ITy,
    /// The handler writes `-> T`: `answer_ty` is `T`, and an answer of another type is `S-Type`.
    answer_declared: bool,
}

/// What the bodies one `BodyLowerer` lowers are lowered in: their item, its type parameters,
/// the capabilities in scope, what `Self` is, and the item's kind.
pub struct BodyContext<'s> {
    pub item: ItemId,
    pub tparams: &'s [TypeParam],
    pub caps: &'s [CapParam],
    pub self_ty: Option<Ty>,
    pub of: BodyOf,
}

/// The item whose bodies are lowered: a function (its row, which an `S-Cap` fix extends), a
/// handler (its clauses' `self.field`s and answer: `answer` when it declares one, else a
/// variable inferred from the clauses, at `at`), or another.
pub enum BodyOf {
    Fn(FnRow),
    Handler {
        name: String,
        fields: Vec<Param>,
        answer: Option<ITy>,
        at: Span,
    },
    Drop,
    Other,
}

/// One body: the type it answers, whether it is a method's (`self` is the receiver), whether
/// it is a function's (its tail weakens a reference as a `return` does, surface.md §8), and
/// whether its parameters and block are a scope of their own inside the item's.
pub struct BodySpec<'s> {
    pub ret: &'s ITy,
    pub method: bool,
    pub tail: bool,
    pub scoped: bool,
}

/// How far a body's reports and the environment's reached (`BodyLowerer::note_since`).
#[derive(Clone, Copy)]
pub struct BodyMark {
    errors: usize,
    env: Mark,
}

/// The function whose body is lowered, outside its closures: the row an `S-Cap` fix extends.
#[derive(Clone)]
pub struct FnRow {
    pub function: String,
    /// Where an atom is added to its row; `None` where no position is known (clauses after a
    /// signature with no result type).
    pub row: Option<RowEnd>,
    pub exposure: Exposure,
    /// The names its row's atoms take; a second atom of one name is `S-Name`.
    pub names: Vec<String>,
    /// Its limit (`within realtime`), as written and resolved.
    pub bound: Option<(String, crate::bound::Bound)>,
    /// Whether code of its body may move to a closure of it: it is no `const fn`, promises no
    /// result fact and is under no limit, each judged of the body as written.
    pub closes: bool,
}

/// The `const` that `e` is, or is a field path of (`TABLE.xs`): a frozen value written out,
/// whose rest needs no drop (W-Const clause 1).
fn const_path(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Const(c, _) => Some(c),
        ExprKind::Field(b, _) => const_path(b),
        _ => None,
    }
}

/// What lowering recorded per expression for `finalize` to pick up, by `ExprId`.
#[derive(Default)]
struct PerExpr {
    targs_itys: HashMap<ExprId, Vec<(ITy, Span)>>,
    /// Built-in calls whose type arguments Core W infers: an unsolved one is dropped, not reported.
    optional_targs: HashSet<ExprId>,
    closure_itys: HashMap<ExprId, (Vec<ICapParam>, Vec<ITy>, ITy)>,
    /// Arithmetic nodes whose Core form waits on their operand's type: `finalize_expr_ast` picks it.
    deferred: HashMap<ExprId, Deferred>,
    /// `|`, `&` and `^` on a type not known where they are lowered: on `Bool`s, `bool_bits`.
    deferred_bits: HashMap<ExprId, ast::BinOp>,
    /// `new`s whose `Alloc` waits on inference: `finalize_expr_ast` picks it.
    pending_allocs: HashMap<ExprId, PendingAlloc>,
    /// The `return`s a `?` on a `Result` makes (`lower_try`): error exits (surface.md §9.3).
    try_exits: HashSet<ExprId>,
    /// Each `discard x`'s local type and written name, judged once settled (`discard_scope`).
    discards: HashMap<ExprId, (ITy, String)>,
    /// The `match`es with the form of an `Option::map`, judged once settled (`judge_maps`).
    maps: HashMap<ExprId, matches::mapped::Candidate>,
}

impl PerExpr {
    /// Forgets every entry of expressions `item`'s `ids`.
    fn truncate(&mut self, item: ItemId, ids: std::ops::Range<u32>) {
        for local in ids {
            let id = ExprId { item, local };
            self.targs_itys.remove(&id);
            self.optional_targs.remove(&id);
            self.closure_itys.remove(&id);
            self.deferred.remove(&id);
            self.deferred_bits.remove(&id);
            self.pending_allocs.remove(&id);
            self.try_exits.remove(&id);
            self.discards.remove(&id);
            self.maps.remove(&id);
        }
    }
}

#[cfg(test)]
thread_local! {
    /// How many expressions `peek` lowered on this thread: a peek lowers its expression twice,
    /// so the tests pin where one is taken (`match_peeks_only_where_an_arm_needs_the_type`).
    pub(in crate::surface::lower) static PEEKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// How many trials `recv_use` ran on this thread (`a_chain_of_index_links_is_peeked_per_link`).
    pub(in crate::surface::lower) static TRIALS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// How many expressions `lower_expr` and `lower_place` lowered on this thread, trials and
    /// peeks included.
    pub(in crate::surface::lower) static LOWERS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The state `rollback` restores: everything a trial lowering records.
struct LowerMark {
    snap: Snapshot,
    nodes: ItemNodes,
    moved: Moved,
    /// This body's errors, and the environment's reports (the ambiguous variant uses,
    /// unresolved names and error nodes recorded with its errors).
    errors: (usize, Mark),
    warnings: usize,
    binders: u32,
    cap_names: usize,
    made: usize,
    names: (u32, u32, u32),
    /// Pending closure literals and the closure counter (`drop_fn_closures`).
    closures: (usize, u32),
    /// The closure-trait bounds noted: one noted since names a type variable that is undone.
    fn_bounds: usize,
}

pub struct BodyLowerer<'a> {
    env: &'a mut Env,
    item_id: ItemId,
    nodes: ItemNodes,
    infer: InferTable,
    caps: CapScope,
    locals: Vec<HashMap<String, Local>>,
    tparams: TpNames,
    /// The enclosing item's type parameters, bounds included (a closure struct takes them).
    tparam_decls: Vec<TypeParam>,
    /// The type parameters bounded `copy` (`ity_is_copy` reads them).
    copy_tparams: TpNames,
    ret_ty: ITy,
    /// Whether the body being lowered is a closure literal's, whose `return` and `?` leave the
    /// closure (reference.md §3.8) and whose result type may still be unsolved.
    in_closure: bool,
    /// Each `?` on an `Option` reported while its closure's result was open, with that result
    /// (`settle_open_option_tries`).
    open_option_tries: Vec<(Span, ITy)>,
    /// Whether the next block lowered is a function's body, whose tail weakens a reference to
    /// `ret_ty` as a `return` does (surface.md §8).
    body_tail: bool,
    self_ty: Option<Ty>,
    in_method: bool,
    clause_ctx: Option<ClauseContext>,
    /// In a closure at an `Fn` bound written where `self` is state, a handler's or a value's in
    /// its `drop` block, and no value it could capture.
    state_hidden: bool,
    /// The item is a handler or a `drop` block, whose `self` is state.
    self_state: bool,
    fn_row: Option<FnRow>,
    loops: Vec<LoopInfo>,
    /// The `comptime for` binders in scope, innermost last.
    reflect_binders: Vec<ReflectBinder>,
    /// Each type parameter bounded `reflect(B̄)`, with the traits `B̄` (Core W names).
    reflect_tparams: Vec<(String, Vec<String>)>,
    wrapping: bool,
    depth: u32,
    next_h: u32,
    /// The last `__pN` a compiled `match` named.
    next_p: u32,
    /// The last `__bN` a borrowed temporary was bound to.
    next_b: u32,
    /// The closure literals at closure-trait bounds this item declared, which number the next
    /// one's struct (`Clo__I_N`, `I` the item's): its name is its item's alone, whatever else
    /// the program lowers (decision 11040).
    next_c: u32,
    /// The receiver `recv_use` resolves the method of, while it does: a receiver lowered meanwhile
    /// is read without looking.
    recv_probe: Option<RecvProbe>,
    /// What looks at expressions found, by the expression (`SeenKey`): a later look at the same
    /// expression takes it from here and lowers nothing, so a chain of index steps and receivers
    /// peeks each link and runs its `recv_use` trial a fixed number of times. It does not bound
    /// lowering: each first look at a link and each trial still lowers the chain below it, so a
    /// chain's lowerings grow with the square of its length.
    seen: HashMap<SeenKey, Vec<Seen>>,
    /// The element borrow an exclusive place `v[i].f` bound (`v[i]`'s span, the `__bN`, its
    /// type), which the read of a compound assignment's place reuses.
    place_elem: Option<(Span, String, ITy)>,
    /// The type each generated `let`, by its name, expects of its value.
    let_types: HashMap<String, ITy>,
    /// Per statement being lowered, innermost last, the `let`s of the temporaries bound before it
    /// (surface.md §5).
    temps: Vec<Vec<Stmt>>,
    /// The type `mk` gave each expression, by `ExprId::local`.
    expr_itys: Vec<ITy>,
    /// The expressions that are surface expressions' values (`surface::Values`), by
    /// `ExprId::local`, truncated with `expr_itys`.
    values: Bits,
    /// The span of the innermost surface expression being lowered that is not an adapter
    /// (`nested`): an expression lowered at that span is the lowering's own, never its value.
    claim: Option<Span>,
    per: PerExpr,
    /// Every `let` name `finalize_block_ast` has passed, in order.
    fin_lets: Vec<String>,
    /// `let`s with no written type whose initializer was still a literal variable when bound.
    literal_lets: HashSet<Span>,
    /// The `__qN` `let`s binding an operand `hold_operand` lowered expecting a region, which
    /// `finalize_block_ast` writes the type of.
    held_lets: HashSet<String>,
    /// Each capability `fresh_h` named, with the handler or trait it is an instance of.
    cap_names: Vec<(String, String)>,
    /// Each local and call lowered here that the program does not write, recorded so messages
    /// name the construct it stands for (`Made`).
    made: Vec<Made>,
    errors: Vec<SurfaceError>,
    /// The warnings of this body (design decision 91), which `close` hands the environment;
    /// never errors, so lowering proceeds as without them.
    warnings: Vec<SurfaceError>,
    /// What the environment had reported when this body started: an error reported since (an
    /// unresolved name) leaves the variables it touched unsolved, which is not reported again.
    env_mark: Mark,
    /// The first binder this body bound (`unused::Uses`).
    binders_from: u32,
    /// The operands `ast::ExprKind::Lowered` stands for, by its index, until lowered: each is taken.
    lowered: Vec<Option<Expr>>,
    /// Each callee type variable a closure-trait bound constrains (`apply::FnBound`).
    fn_bounds: Vec<(ITy, apply::FnBound)>,
    /// Closure literals at closure-trait bounds, their items emitted once the body settles.
    fn_closures: Vec<construct::PendingClosure>,
    /// The effect-generic handlers' instances this body installed, each the program's first
    /// (`generic::register`): their handlers are lowered once every body is.
    instances: Vec<Instance>,
    /// Inside a closure literal at a trait with an associated row: the capabilities the
    /// enclosing function names, which its body cannot (`S-Cap`, design decision 74).
    closure_hidden: Vec<String>,
    /// The closure literal whose body is being lowered, the innermost: the unit an `S-Cap` in
    /// it is reported once in (`Lack`), apart from the code around it.
    closure_unit: Option<Span>,
    /// What the canonical-impl search under way may still spend of `CANON_LIMIT`, as Core W's
    /// resolution does (R-Canon clause 13; `match_canonical_impl_within`); `None` outside one.
    canon_left: Option<usize>,
    /// Whether the binders bound now are judged (`unused::Uses`): not an `extern`'s
    /// parameters, which its foreign signature fixes.
    judge_binders: bool,
}

/// `?` on an `Option` in a closure whose result type nothing has fixed when it is lowered
/// (`settle_open_option_tries` replaces it where the rest of the body fixes another).
const OPEN_OPTION_TRY: &str = "`?` on an `Option` returns `None` from the closure, and nothing has fixed the closure's result type yet: write it, `|…| -> Option<…> { … }`";

impl<'a> BodyLowerer<'a> {
    /// The lowerer of the bodies of one item, in `cx`: its capabilities bound, a handler's
    /// answer known or a variable.
    pub fn open(env: &'a mut Env, cx: BodyContext<'_>) -> Self {
        let tparams = cx.tparams;
        let mut bl = BodyLowerer {
            env_mark: env.report.mark(),
            binders_from: env.uses.binders_mark(),
            env,
            item_id: cx.item,
            nodes: ItemNodes::default(),
            infer: InferTable::new(),
            caps: CapScope::new(),
            locals: vec![HashMap::new()],
            tparams: TpNames::of(tparams),
            tparam_decls: tparams.to_vec(),
            copy_tparams: TypeParam::types(tparams)
                .filter(|tp| tp.bound.copy)
                .map(|tp| tp.name.clone())
                .collect(),
            ret_ty: ITy::Unit,
            in_closure: false,
            open_option_tries: Vec::new(),
            body_tail: false,
            self_ty: cx.self_ty,
            in_method: false,
            clause_ctx: None,
            state_hidden: false,
            self_state: matches!(cx.of, BodyOf::Handler { .. } | BodyOf::Drop),
            fn_row: None,
            loops: Vec::new(),
            reflect_binders: Vec::new(),
            reflect_tparams: (TypeParam::types(tparams))
                .filter_map(|tp| {
                    let r = tp.bound.reflect.as_ref()?;
                    let traits = r.traits.iter().map(|(t, _)| t.clone()).collect();
                    Some((tp.name.clone(), traits))
                })
                .collect(),
            wrapping: false,
            depth: 0,
            next_h: 0,
            next_p: 0,
            next_b: 0,
            next_c: 0,
            recv_probe: None,
            seen: HashMap::new(),
            place_elem: None,
            let_types: HashMap::new(),
            temps: Vec::new(),
            expr_itys: Vec::new(),
            values: Bits::default(),
            claim: None,
            per: PerExpr::default(),
            fin_lets: Vec::new(),
            literal_lets: HashSet::new(),
            held_lets: HashSet::new(),
            cap_names: Vec::new(),
            made: Vec::new(),
            errors: Vec::new(),
            warnings: Vec::new(),
            lowered: Vec::new(),
            fn_bounds: Vec::new(),
            fn_closures: Vec::new(),
            instances: Vec::new(),
            closure_hidden: Vec::new(),
            closure_unit: None,
            canon_left: None,
            judge_binders: true,
        };
        match cx.of {
            BodyOf::Fn(row) => bl.fn_row = Some(row),
            BodyOf::Handler {
                name,
                fields,
                answer,
                at,
            } => {
                let answer_declared = answer.is_some();
                let answer_ty = answer.unwrap_or_else(|| bl.infer.fresh_var(at, false));
                bl.clause_ctx = Some(ClauseContext {
                    handler: name,
                    fields,
                    answer_ty,
                    answer_declared,
                });
            }
            BodyOf::Drop | BodyOf::Other => {}
        }
        bl.caps.bind_cap_params(bl.env, cx.caps);
        bl
    }

    /// Lowers one body of the item: `bind` binds its parameters, then `block` is lowered
    /// against `spec.ret` and unified with it (`mismatch` reports a body of another type, given
    /// that type resolved) and settled.
    pub fn lower_body(
        &mut self,
        spec: BodySpec<'_>,
        bind: impl FnOnce(&mut Self),
        block: &ast::Block,
        mismatch: impl FnOnce(&mut Self, ITy),
    ) -> Block {
        self.ret_ty = spec.ret.clone();
        self.in_method = spec.method;
        self.body_tail = spec.tail;
        if spec.scoped {
            self.push_scope();
        }
        bind(self);
        let (mut body, ty) = self.lower_block_in_current_scope(block, Some(spec.ret));
        if !self.infer.unify(spec.ret, &ty) {
            let found = self.infer.resolve(&ty);
            mismatch(self, found);
        }
        if spec.scoped {
            self.pop_scope();
        }
        self.finish_block(&mut body);
        body
    }

    /// Makes `body`, a clause's of op `op`, answer the op, of type `ret`, with its value
    /// (surface.md §3 "Answering clauses"), and returns the continuation the clause of `kind`
    /// binds: `{ let __r = { body } on_abort { cancel __k }; resume __k(__r) }`, a `linear`
    /// clause's with no guard. A `return v` of it leaves a loop around the body with `v`. The
    /// continuation is named for its op, so that a message tells whose caller it is.
    pub fn answer_op(&mut self, body: &mut Block, ret: &Ty, kind: Kind, op: &str) -> String {
        const R: &str = "__r";
        const ANSWER: &str = "__answer";
        let k = format!("{ANSWERED}{op}");
        let (span, end) = (body.span, body.end);
        let ret = ITy::from_ty(ret);
        let empty = self.mk_block(Vec::new(), None, span, end);
        let mut inner = std::mem::replace(body, empty);
        let mut exits = Exits::default();
        returns_to_break(ChildMut::Block(&mut inner), ANSWER, false, &mut exits);
        let Exits { early, stray } = exits;
        // With no `return` there is no loop, and the checker reports them (W-Exit).
        for (what, at) in stray.iter().filter(|_| !early.is_empty()) {
            let msg = format!(
                "`{what}` is outside any `loop` in this clause; `return v` answers `{op}` early"
            );
            self.err(SRule::Name, *at, msg);
        }
        for (v, at) in &early {
            let found = v.map_or(ITy::Unit, |v| self.expr_itys[v.local as usize].clone());
            if !self.infer.unify(&ret, &found) {
                self.answers_other(op, &ret, &found, *at);
            }
        }
        // A block, where the drop pass destroys the parameters the body leaves (`answering`).
        let mut value = self.mk(ExprKind::Block(inner), span, ret.clone());
        if !early.is_empty() {
            let label = Some(ANSWER.to_string());
            let exit = self.mk(
                ExprKind::Break(label.clone(), Some(Box::new(value))),
                span,
                ITy::Never,
            );
            let once = self.mk_block(Vec::new(), Some(Box::new(exit)), span, end);
            value = self.mk(ExprKind::Loop(label, once), span, ret.clone());
        }
        if kind == Kind::Once {
            let cancel = self.mk(ExprKind::Cancel(k.clone()), span, ITy::Unit);
            let guard = self.mk_block(vec![Stmt::Expr(cancel)], None, span, end);
            let guarded = ExprKind::OnAbort(Box::new(value), Guard::Block(guard));
            value = self.mk(guarded, span, ret.clone());
        }
        let answer = self.answer().cloned().unwrap_or(ITy::Unit);
        let r = self.mk(ExprKind::Var(R.to_string()), span, ret);
        let resume = self.mk(ExprKind::Resume(k.clone(), Box::new(r)), span, answer);
        body.stmts.push(Stmt::Let {
            name: R.to_string(),
            ty: None,
            ty_span: Span::default(),
            init: value,
            span,
        });
        body.tail = Some(Box::new(resume));
        self.made.push(Made::Caller {
            name: k.clone(),
            op: op.to_string(),
        });
        k
    }

    /// Reports that a clause answers op `op`, of type `ret`, with a value of type `found`.
    pub fn answers_other(&mut self, op: &str, ret: &ITy, found: &ITy, at: Span) {
        let found = self.infer.resolve(found);
        let msg = format!("this clause answers `{op}` with `{found}`; the op returns `{ret}`");
        self.err(SRule::Type, at, msg);
    }

    /// A type the body's lowering solves, for a body whose result type it infers.
    pub fn fresh_ty(&mut self, span: Span) -> ITy {
        self.infer.fresh_var(span, false)
    }

    /// `ty` as far as the body's lowering solved it.
    pub fn resolved(&self, ty: &ITy) -> ITy {
        self.infer.resolve(ty)
    }

    /// The answer type of the handler whose clauses are lowered: the declared one or the
    /// variable inferred from its clauses.
    pub fn answer(&self) -> Option<&ITy> {
        self.clause_ctx.as_ref().map(|c| &c.answer_ty)
    }

    /// Binds capability `entry` (a `finally(c)`) in the current scope.
    pub fn bind_cap(&mut self, entry: CapEntry) {
        self.caps.bind(self.env, entry);
    }

    /// Written parameter type `t`, with `Self` the type `self_ty` (an impl's target), naming
    /// the parameters bound so far as values.
    pub fn lower_param_ty(&mut self, t: &ast::Ty, self_ty: Option<&Ty>) -> Ty {
        let locals = &self.locals;
        let value = |n: &str| local_core_name(locals, n);
        let sc = TyScope::new(&self.tparams)
            .with_self(self_ty)
            .with_values(&value);
        let ty = lower_ty(self.env, t, sc);
        self.read_origins(&ty);
        ty
    }

    /// How far this body's reports and the environment's reached.
    pub fn report_mark(&self) -> BodyMark {
        BodyMark {
            errors: self.errors.len(),
            env: self.env.report.mark(),
        }
    }

    /// Appends `note` to the message of each error reported since `m`, this body's and the
    /// environment's.
    pub fn note_since(&mut self, m: BodyMark, note: &str) {
        for e in &mut self.errors[m.errors..] {
            e.msg.push_str(note);
        }
        self.env.report.note_since(m.env, note, |_| true);
    }

    /// Whether no error was reported since `m`, by this body or the environment.
    pub fn clean_since(&self, m: BodyMark) -> bool {
        self.errors.len() == m.errors && self.env.report.clean_since(m.env)
    }

    /// Ends the item: its nodes and their types go to `out`, its errors, warnings and the names
    /// it generated to the environment, and its closure-trait literals become items, its
    /// instances wait in `out`. A handler with no declared answer gets the one its clauses
    /// inferred, if any.
    pub fn close(mut self, out: &mut Output) -> Option<Ty> {
        let inferred = (self.clause_ctx.as_ref())
            .filter(|c| !c.answer_declared)
            .and_then(|c| self.infer.zonk(&c.answer_ty).ok())
            .filter(|t| !matches!(t, Ty::Never | Ty::Error));
        let closures = self.take_fn_closures();
        let failed = self.failed();
        let tys = self.expr_types();
        let values = std::mem::take(&mut self.values);
        let try_exits = self.take_try_exits();
        // S-Cap's fix for `Panic`, which R-OverflowFact offers for a trap in this function.
        let panic_row = self.row_fix("Panic", &[], None);
        let BodyLowerer {
            env,
            item_id,
            nodes,
            warnings,
            cap_names,
            made,
            instances,
            binders_from,
            env_mark,
            mut errors,
            ..
        } = self;
        // A body that failed may not have lowered the code reading its binders.
        if failed {
            env.uses.exempt_since(binders_from);
        }
        env.report.with_below(env_mark, failed, &mut errors);
        env.report.body(errors, warnings);
        env.records.body(item_id, cap_names, made);
        if let Some(fix) = panic_row {
            env.records.panic_row(item_id, fix);
        }
        out.prog.items[item_id.index()] = nodes;
        if failed {
            out.failed_bodies.push(item_id);
        }
        out.try_exits.extend(try_exits);
        out.instances.extend(instances);
        for c in closures {
            closure::emit(env, out, item_id, (&tys, &values), c);
        }
        out.types.set_item(item_id, tys, values);
        inferred
    }

    pub fn err(&mut self, rule: SRule, span: Span, msg: impl Into<String>) {
        self.errors.push(SurfaceError::new(rule, span, msg));
    }

    /// Reports `msg` as a warning: nothing it says changes what is lowered or accepted.
    pub fn warn(&mut self, rule: SRule, span: Span, msg: impl Into<String>) {
        self.warnings.push(SurfaceError::new(rule, span, msg));
    }

    /// `?` on an `Option` in code returning `ret`, which is no `Option`.
    fn option_try_msg(&mut self, ret: &ITy) -> String {
        let shown = self.infer.zonk_lossy(ret);
        let fix = match ret {
            ITy::Named(n, _, _) if n == "Result" => "which returns `Err(err)` on `None`",
            _ => "which throws `err` on `None` through the row's `Throw`",
        };
        format!(
            "`?` on an `Option` returns `None` early, so it needs code returning an `Option`, and this returns `{shown}`: write `.ok_or(err)?`, {fix}, or `match` on the `Option`"
        )
    }

    /// At a closure's end: each `?` on an `Option` reported while the closure's result was
    /// open, whose result the rest of the body has since fixed as another type than an
    /// `Option` (a tail answering a `Result`), gets the message for that type instead, since
    /// writing `-> Option<…>` would not check.
    fn settle_open_option_tries(&mut self) {
        for (span, ret) in std::mem::take(&mut self.open_option_tries) {
            let ret = self.infer.resolve(&ret);
            match &ret {
                ITy::Var(_) => {
                    self.open_option_tries.push((span, ret));
                    continue;
                }
                ITy::Named(n, _, _) if n == "Option" => continue,
                _ => {}
            }
            let msg = self.option_try_msg(&ret);
            let reported = (self.errors.iter_mut())
                .find(|e| e.span == span && e.rule == SRule::Type && e.msg == OPEN_OPTION_TRY);
            if let Some(e) = reported {
                e.msg = msg;
            }
        }
    }

    /// `err` with the edit that removes it.
    pub fn err_fix(&mut self, rule: SRule, span: Span, msg: impl Into<String>, fix: EditFix) {
        let mut e = SurfaceError::new(rule, span, msg);
        e.fix = Some(Box::new(fix));
        self.errors.push(e);
    }

    /// A capability name for an instance of handler or trait `of` (a Core W name).
    fn fresh_h(&mut self, of: &str) -> String {
        self.next_h += 1;
        let name = format!("__h{}", self.next_h);
        self.cap_names.push((name.clone(), of.to_string()));
        name
    }

    /// The Core W name of a capability binder written or defaulted `name`: `name` itself, or a
    /// fresh one when an enclosing capability still resolvable here is passed as `name`, which the
    /// new binder would shadow in Core W (decision 5190).
    fn unshadowed_cap(&mut self, name: &str) -> String {
        if self.caps.passed_as(name).is_some() {
            self.fresh_h(name)
        } else {
            name.to_string()
        }
    }

    /// Whether the enclosing capability Core W passes as `name` serves the region it names.
    fn names_own_region(&self, name: &str) -> bool {
        (self.caps.passed_as(name)).is_some_and(|c| c.region.as_deref() == Some(name))
    }

    fn mk(&mut self, kind: ExprKind, span: Span, ty: ITy) -> Expr {
        let id = ExprId {
            item: self.item_id,
            local: self.nodes.exprs,
        };
        self.nodes.exprs += 1;
        self.expr_itys.push(ty);
        Expr { kind, span, id }
    }

    /// The type `mk` gave expression `id` of this body.
    fn ity(&self, id: ExprId) -> &ITy {
        &self.expr_itys[id.local as usize]
    }

    /// The type `mk` gave expression `id` of this body, to settle it.
    fn ity_mut(&mut self, id: ExprId) -> &mut ITy {
        &mut self.expr_itys[id.local as usize]
    }

    /// `kind` as an expression of type `ty`, with that type.
    fn typed(&mut self, kind: ExprKind, span: Span, ty: ITy) -> (Expr, ITy) {
        (self.mk(kind, span, ty.clone()), ty)
    }

    /// A use of the `const` with Core W name `core`: a fresh copy of its value, of its declared
    /// type (surface.md §8).
    fn lower_const_use(&mut self, core: &str, span: Span, expected: Option<&ITy>) -> (Expr, ITy) {
        let ty = ITy::from_ty(self.env.decls.const_ty(core).expect("declared"));
        if let Some(variant) = self.empty_variant(core, &ty) {
            self.env.uses.match_const(core);
            // Its type may own a home, which each use has its own of.
            let home = self.infer.fresh_reg(self.caps.ambient_region());
            let ty = ty.subst_region(AMBIENT, &home);
            self.unify_expected(expected, &ty);
            let ITy::Named(_, _, targs) = &ty else {
                unreachable!("an enum's type")
            };
            if targs.is_empty() {
                return self.typed(ExprKind::Var(variant), span, ty);
            }
            let targs = targs.iter().map(|t| (t.clone(), span)).collect();
            let call = ExprKind::Call {
                callee: variant,
                targs: Vec::new(),
                caps: Vec::new(),
                args: Vec::new(),
            };
            let (call, ty) = self.typed(call, span, ty);
            self.per.targs_itys.insert(call.id, targs);
            return (call, ty);
        }
        self.unify_expected(expected, &ty);
        self.typed(ExprKind::Const(core.to_string(), None), span, ty)
    }

    /// The variant that holds nothing `const` `core` is written as, where its type `ty` is not
    /// frozen (core.md W-Const clause 1): each use of the `const` is the variant's.
    fn empty_variant(&self, core: &str, ty: &ITy) -> Option<String> {
        let ITy::Named(en, ..) = ty else {
            return None;
        };
        if self.is_frozen(ty, &mut Vec::new()) {
            return None;
        }
        let init = self.env.decls.const_init(core)?;
        let name = match &init.expr.kind {
            ast::ExprKind::Name(v) => v,
            ast::ExprKind::Path(path) => path.last()?,
            _ => return None,
        };
        let decl = self.env.decls.enum_decl(en)?;
        let i = self
            .env
            .decls
            .variant_index(en, self.env.decls.variant_core(en, &name.name)?)?;
        let v = &decl.variants[i];
        v.fields.is_empty().then(|| v.name.clone())
    }

    /// The node an `S-` error leaves: Core W's `()` typed `{error}`.
    fn error_node(&mut self, span: Span) -> (Expr, ITy) {
        self.env.report.error_node(span);
        self.typed(ExprKind::Unit, span, ITy::Error)
    }

    /// Unifies the type the context expects, if any, with `ty`.
    fn unify_expected(&mut self, expected: Option<&ITy>, ty: &ITy) {
        if let Some(exp) = expected {
            self.infer.unify(exp, ty);
        }
    }

    /// A block holding only the literal `b`.
    fn bool_block(&mut self, b: bool, span: Span) -> Block {
        let lit = self.mk(ExprKind::Bool(b), span, ITy::Bool);
        self.mk_block(Vec::new(), Some(Box::new(lit)), span, span)
    }

    /// `if c { false } else { true }`.
    fn negate(&mut self, c: Expr, span: Span) -> Expr {
        let then_b = self.bool_block(false, span);
        let else_b = self.bool_block(true, span);
        self.mk(ExprKind::If(Box::new(c), then_b, else_b), span, ITy::Bool)
    }

    /// Written type `t` in this body's scope: its type parameters, `Self`, the ambient region,
    /// and an origin naming a local by its Core W name.
    fn lower_written_ty(&mut self, t: &ast::Ty) -> Ty {
        self.lower_written_ty_in(t, None)
    }

    /// `lower_written_ty`, its unwritten regions `binder` when given: a boxed closure type's
    /// binder that a written borrow elides (`lower_closure`).
    fn lower_written_ty_in(&mut self, t: &ast::Ty, binder: Option<&str>) -> Ty {
        let locals = &self.locals;
        let value = |n: &str| local_core_name(locals, n);
        let region = |n: &str| region_core_name(locals, &self.caps, n);
        let sc = TyScope::new(&self.tparams)
            .with_self(self.self_ty.as_ref())
            .with_values(&value)
            .with_regions(&region);
        let sc = match binder {
            Some(b) => sc.elided_in(b),
            None => sc.in_region(self.caps.ambient_region()),
        };
        let ty = lower_ty(self.env, t, sc);
        self.read_origins(&ty);
        ty
    }

    fn lower_ity(&mut self, t: &ast::Ty) -> ITy {
        ITy::from_ty(&self.lower_written_ty(t))
    }

    fn mk_block(
        &mut self,
        stmts: Vec<Stmt>,
        tail: Option<Box<Expr>>,
        span: Span,
        end: Span,
    ) -> Block {
        let id = BlockId {
            item: self.item_id,
            local: self.nodes.blocks,
        };
        self.nodes.blocks += 1;
        Block {
            stmts,
            tail,
            span,
            end,
            id,
        }
    }

    /// Whether control never passes statement `s`: an expression of type `!`.
    fn diverges(&self, s: &Stmt) -> bool {
        matches!(s, Stmt::Expr(e) if *self.infer.shallow_resolve(self.ity(e.id)) == ITy::Never)
    }

    fn push_scope(&mut self) {
        self.locals.push(HashMap::new());
        self.caps.push_frame();
    }

    fn pop_scope(&mut self) {
        self.locals.pop();
        self.caps.pop_frame();
    }

    /// Binds local `name` in the innermost scope, a region owner's `Free` with it; returns its
    /// Core W name (`Env::local_name`). A local that shadows another of its name still in scope
    /// takes a fresh one (`binder_core`): the shadowed value lives to its own scope's end, where
    /// the implicit drops and the exits between name it apart from the new one (decision 5960).
    /// A region owner keeps its name, as its region is named after it.
    pub fn bind_local(&mut self, name: &str, at: Option<Span>, ty: ITy) -> String {
        let owner = self.names_region(&ty);
        let core = if !owner && self.local(name).is_some() {
            self.binder_core(name)
        } else {
            self.env.local_name(name, owner, at.map(|s| s.file))
        };
        self.bind_local_as(name, at, ty, core.clone());
        core
    }

    /// Binds parameter `name` as `bind_local` does, but by its own name even over a local in
    /// scope: a parameter list's duplicate stays one for Core W's W-Name, and no implicit drop
    /// of the body it starts names a slot outside it.
    pub fn bind_param(&mut self, name: &str, at: Option<Span>, ty: ITy) -> String {
        let owner = self.names_region(&ty);
        let core = self.env.local_name(name, owner, at.map(|s| s.file));
        self.bind_local_as(name, at, ty, core.clone());
        core
    }

    /// Whether a local of type `ty` names a region: an owner, or a borrow of one.
    fn names_region(&mut self, ty: &ITy) -> bool {
        match self.infer.shallow_resolve(ty) {
            ITy::Owner(..) => true,
            ITy::Borrow(_, inner, _) => {
                matches!(self.infer.shallow_resolve(inner), ITy::Owner(..))
            }
            _ => false,
        }
    }

    /// Binds `name` as Core W local `core` (a parameter the signature named).
    pub fn bind_local_as(&mut self, name: &str, at: Option<Span>, ty: ITy, core: String) {
        if matches!(self.infer.shallow_resolve(&ty), ITy::Owner(..)) {
            self.caps.bind_owner(self.env, name);
        }
        if core != name {
            self.env.records.local(core.clone(), name.to_string());
        }
        self.insert_local(name, at, ty, core);
    }

    /// Binds `name`, Core W local `core`, in the innermost scope; `at` is its binder, recorded
    /// as a declaration, and judged unless its name starts with `_` or it binds `self`.
    pub fn insert_local(&mut self, name: &str, at: Option<Span>, ty: ITy, core: String) {
        let mut id = None;
        if let Some(at) = at {
            if is_expr_form(name) {
                let msg = format!("`{name}` is a built-in expression form; it cannot name a local");
                self.err(SRule::Name, at, msg);
            }
            // A value is not named like a `const` in scope (W-Name clause 6). A root module's
            // `const` keeps its name in Core W, which reports the binder itself.
            if let Some(c) = self.env.const_named(at.file, name)
                && c != name
            {
                let msg = format!(
                    "value `{name}` is named like the const `{name}`: a value is not named like a `const`"
                );
                self.err(SRule::Name, at, msg);
            }
            self.env.nav.record_decl(Target::Local(at), at);
            // A region's owner is named by the types and capabilities it serves, which record
            // no read: it is not judged.
            if self.judge_binders
                && !name.starts_with('_')
                && name != "self"
                && self.env.uses.judged(at.file)
                && !self.names_region(&ty)
            {
                id = Some(self.env.uses.bind(at));
            }
        }
        self.locals.last_mut().expect("local scope").insert(
            name.to_string(),
            Local {
                ty,
                at,
                core,
                id,
                closure: None,
            },
        );
    }

    /// Records a read of the innermost local named `name`, if any is: a callee, a region's
    /// activation.
    pub fn read_local(&mut self, name: &str) {
        if let Some(id) = self.local(name).and_then(|l| l.id) {
            self.env.uses.read(id);
        }
    }

    /// Records a read of the innermost local whose Core W name is `core`, if any is: one a
    /// signature or a written type names (`unused::named_roots`).
    pub fn read_core(&mut self, core: &str) {
        let local = (self.locals.iter().rev()).find_map(|s| s.values().find(|l| l.core == core));
        if let Some(id) = local.and_then(|l| l.id) {
            self.env.uses.read(id);
        }
    }

    /// Records a read of each local a fact's constant part within `within` writes where module
    /// scope cannot read it (`unused::Uses::spoken`): S-Name's, never also unused.
    pub fn read_spoken(&mut self, within: Span) {
        let names: Vec<String> = self
            .env
            .uses
            .spoken_in(within)
            .map(str::to_string)
            .collect();
        for name in &names {
            self.read_local(name);
        }
    }

    /// Records a read of each local the borrow origins of written type `t` name: an annotation
    /// (`let r: &{x, y} Int`) or a parameter's type speaks of them.
    fn read_origins(&mut self, t: &Ty) {
        let mut roots = Vec::new();
        super::unused::named_roots([t], [], &mut roots);
        for r in roots {
            self.read_core(r);
        }
    }

    /// Runs `f` binding nothing it judges: an `extern`'s parameters, a parameter its list
    /// binds twice.
    pub fn unjudged<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let was = std::mem::replace(&mut self.judge_binders, false);
        let out = f(self);
        self.judge_binders = was;
        out
    }

    /// Binds parameter `name` as `bind_param` does, unjudged when its list binds the name
    /// twice (`twice`), which W-Name reports: Rust's liveness skips a duplicate binding. `_`
    /// binds nothing, so each of several is a Core W parameter of its own.
    pub fn bind_listed_param(
        &mut self,
        twice: &[&str],
        name: &str,
        at: Option<Span>,
        ty: ITy,
    ) -> String {
        if name == "_" && twice.contains(&name) {
            self.next_b += 1;
            let core = format!("__b{}", self.next_b);
            self.bind_local_as(name, at, ty, core.clone());
            return core;
        }
        match twice.contains(&name) {
            true => self.unjudged(|s| s.bind_param(name, at, ty)),
            false => self.bind_param(name, at, ty),
        }
    }

    /// The innermost local named `name`.
    fn local(&self, name: &str) -> Option<&Local> {
        self.locals.iter().rev().find_map(|s| s.get(name))
    }

    pub fn lookup_local(&self, name: &str) -> Option<ITy> {
        self.local(name).map(|l| l.ty.clone())
    }

    /// A capability named `name` written at `at` (a value, a perform receiver, a call's `[c]`):
    /// a use of the binder that declares it, or, for a row atom named after its effect
    /// (`with Admit`, then `Admit.reserve(n)`), a use of that effect.
    pub fn use_cap(&mut self, name: &str, at: Span) {
        let Some(ce) = self.caps.lookup_by_name(name) else {
            return;
        };
        let target = match ce.binder {
            Some(binder) => Target::Local(binder),
            None => Target::Item(ce.effect.name().to_string()),
        };
        self.env.nav.record_use(at, target);
    }

    /// The capability `c` that a call, a `with`, a `new` or a `destroy` writes in its `[…]`, as
    /// Core W passes it (`unshadowed_cap`); a use of its binder.
    fn written_cap(&mut self, c: &CapArg) -> CapArg {
        let mut c = c.clone();
        if let CapArgKind::Name(n) = &c.kind {
            self.use_cap(n, c.span);
            if let Some(entry) = self.caps.lookup_by_name(n) {
                c.kind = entry.arg_kind.clone();
            }
        }
        c
    }

    fn written_caps(&mut self, caps: Option<&[CapArg]>) -> Option<Vec<CapArg>> {
        Some(caps?.iter().map(|c| self.written_cap(c)).collect())
    }

    /// Reports each of `caps`, written at the call or `new` at `at`, that names a local owning a
    /// region, which is no capability: it gives one by `with`, as a borrow of it does not
    /// (R-Owner). Alone, its help writes that.
    fn owner_as_cap(&mut self, caps: &[CapArg], at: Span) {
        for c in caps {
            let CapArgKind::Name(n) = &c.kind else {
                continue;
            };
            let owns = (self.lookup_local(n))
                .is_some_and(|t| matches!(self.infer.shallow_resolve(&t), ITy::Owner(..)));
            if self.caps.lookup_by_name(n).is_some() || !owns {
                continue;
            }
            let msg = format!(
                "`{n}` owns a region and is no capability: inside `with {n} {{ … }}` the `Alloc` in scope serves it"
            );
            let mut e = SurfaceError::new(SRule::Cap, c.span, msg);
            if let [_] = caps {
                let point = |p: u32| Span { lo: p, hi: p, ..at };
                let brackets = Span {
                    lo: c.span.lo - 1,
                    hi: c.span.hi + 1,
                    ..c.span
                };
                e.fix = Some(Box::new(EditFix {
                    title: format!("write `with {n} {{ … }}` around it, and no `[{n}]`"),
                    applicable: true,
                    edits: vec![
                        (point(at.lo), format!("with {n} {{ ")),
                        (brackets, String::new()),
                        (point(at.hi), " }".to_string()),
                    ],
                }));
            }
            self.errors.push(e);
        }
    }

    /// The local `id` names; the use is recorded against its binder.
    pub fn use_local(&mut self, id: &ast::Ident) -> Option<Local> {
        let local = self.local(&id.name)?.clone();
        if let Some(at) = local.at {
            self.env.nav.record_use(id.span, Target::Local(at));
        }
        if let Some(b) = local.id {
            self.env.uses.read(b);
        }
        Some(local)
    }

    fn lower_block(&mut self, b: &ast::Block, expected: Option<&ITy>) -> (Block, ITy) {
        self.push_scope();
        let (block, ty) = self.lower_block_in_current_scope(b, expected);
        self.pop_scope();
        (block, ty)
    }

    fn lower_block_in_current_scope(
        &mut self,
        b: &ast::Block,
        expected: Option<&ITy>,
    ) -> (Block, ITy) {
        let body_tail = std::mem::take(&mut self.body_tail);
        let mut stmts = Vec::new();
        for (i, s) in b.stmts.iter().enumerate() {
            match s {
                ast::Stmt::Let {
                    name,
                    ty,
                    init,
                    span,
                } => self.lower_let(name, ty.as_ref(), init, *span, &mut stmts),
                // `let p = e; rest` is `match e { p => { rest } }` (surface.md §5): the rest of
                // the block is the arm, so `p`'s binders live to the block's end.
                ast::Stmt::LetPat {
                    pattern,
                    ty,
                    init,
                    els,
                    span,
                } => {
                    let rest = ast::Block {
                        stmts: b.stmts[i + 1..].to_vec(),
                        tail: b.tail.clone(),
                        span: Span {
                            hi: b.span.hi,
                            ..*span
                        },
                        end: b.end,
                    };
                    let (tail, ty) = self.lower_let_pattern(
                        pattern,
                        ty.as_ref(),
                        init,
                        els.as_ref(),
                        *span,
                        rest,
                        &mut stmts,
                        expected,
                    );
                    let block = self.mk_block(stmts, Some(Box::new(tail)), b.span, b.end);
                    return (block, ty);
                }
                ast::Stmt::Expr(e) => {
                    let (pre, expr, _) = self.lower_stmt_expr(e, None);
                    stmts.extend(pre);
                    stmts.push(Stmt::Expr(expr));
                }
            }
        }
        let (tail, ty) = match &b.tail {
            Some(t) => {
                self.push_stmt();
                let (te, tty) = self.lower_expr(t, expected);
                let (te, tty) = match expected {
                    Some(e) if body_tail => self.weaken_arg(e, &[], te, tty),
                    Some(e) => self.unsize_arg(e, te, tty),
                    None => (te, tty),
                };
                stmts.extend(self.pop_stmt());
                self.unify_expected(expected, &tty);
                (Some(Box::new(te)), tty)
            }
            // A block with a statement of type `!` and no tail, `{ return 0; }`, has type `!`, as
            // in Rust: typed `Unit`, as the first arm of a `match` or branch of an `if` it made
            // the whole `Unit`, and the drops at a scope's end then discarded its value.
            None if stmts.iter().any(|s| self.diverges(s)) => (None, ITy::Never),
            None => {
                self.unify_expected(expected, &ITy::Unit);
                (None, ITy::Unit)
            }
        };
        let block = self.mk_block(stmts, tail, b.span, b.end);
        (block, ty)
    }

    /// `let name [: ty] = init;`, pushed onto `stmts` with the temporaries `init` binds.
    fn lower_let(
        &mut self,
        name: &ast::Ident,
        ty: Option<&ast::Ty>,
        init: &ast::Expr,
        span: Span,
        stmts: &mut Vec<Stmt>,
    ) {
        let (written_ty, written_ity, ty_span) = match ty {
            Some(t) => {
                let wt = self.lower_written_ty(t);
                let wity = ITy::from_ty(&wt);
                (Some(wt), Some(wity), t.span)
            }
            None => (None, self.let_types.remove(&name.name), Span::default()),
        };
        self.push_stmt();
        let errors = self.errors.len();
        let (init_expr, init_ty) = self.lower_expr(init, written_ity.as_ref());
        let closure = self.name_closure(init, errors);
        let (init_expr, init_ty) = match &written_ity {
            Some(wt) => self.weaken_arg(wt, &[], init_expr, init_ty),
            None => (init_expr, init_ty),
        };
        stmts.extend(self.pop_stmt());
        let var_ty = match &written_ity {
            Some(wt) => {
                self.infer.unify(wt, &init_ty);
                wt.clone()
            }
            None => init_ty,
        };
        if written_ity.is_none() && self.infer.is_literal(&var_ty) {
            self.literal_lets.insert(span);
        }
        // A synthetic let shares its initializer's span; it must not shadow that use in Nav.
        let binder = (!name.name.starts_with("__") && name.name != "_").then_some(name.span);
        let core = self.bind_local(&name.name, binder, var_ty);
        if let (Some(_), Some(l)) = (&closure, self.locals.last_mut()) {
            l.get_mut(&name.name).expect("bound above").closure = closure;
        }
        stmts.push(Stmt::Let {
            name: core,
            ty: written_ty,
            ty_span,
            init: init_expr,
            span,
        });
    }

    /// `let pattern [: ty] = init;` followed by the block's `rest`: `match init { pattern =>
    /// { rest } }`, its value the block's (decision 4487). A written type binds `init` to a
    /// `__let` of that type first, which the `match` then takes. With `else { els }` the
    /// `match` has a second arm, `_ => { els }` (decision 4825).
    #[allow(clippy::too_many_arguments)]
    fn lower_let_pattern(
        &mut self,
        pattern: &ast::Pattern,
        ty: Option<&ast::Ty>,
        init: &ast::Expr,
        els: Option<&ast::Block>,
        span: Span,
        rest: ast::Block,
        stmts: &mut Vec<Stmt>,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        if matches!(init.kind, ast::ExprKind::Uninit) {
            self.err(
                SRule::Parse,
                span,
                "a `let` with a pattern needs an initialiser: `let (a, b) = e;`",
            );
        }
        let scrutinee = match ty {
            Some(t) => {
                let name = ast::Ident {
                    name: "__let".to_string(),
                    span: pattern.span(),
                };
                self.lower_let(&name, Some(t), init, span, stmts);
                ast::Expr {
                    kind: ast::ExprKind::Name(name),
                    span: init.span,
                }
            }
            None => init.clone(),
        };
        let mut arms = vec![ast::Arm {
            pattern: pattern.clone(),
            guard: None,
            body: ast::Expr {
                span: rest.span,
                kind: ast::ExprKind::Block(rest),
            },
            span: pattern.span(),
        }];
        arms.extend(els.map(|b| ast::Arm {
            pattern: ast::Pattern::Wildcard(b.span),
            guard: None,
            body: ast::Expr {
                span: b.span,
                kind: ast::ExprKind::Block(b.clone()),
            },
            span: b.span,
        }));
        let m = ast::Expr {
            kind: ast::ExprKind::Match {
                borrow: None,
                scrutinee: Box::new(scrutinee),
                form: match els {
                    Some(_) => ast::MatchForm::LetElse,
                    None => ast::MatchForm::Let,
                },
                arms,
            },
            span,
        };
        // The `match` is sugar at the `let`'s span (a `for` pattern's, `let p = __for;`).
        let (pre, e, ty) = self.claimed(span, |bl| bl.lower_stmt_expr(&m, expected));
        stmts.extend(pre);
        self.unify_expected(expected, &ty);
        (e, ty)
    }

    /// Lowers the expression of one statement or tail, with the `let`s of the temporaries its
    /// borrows bound (surface.md §5), which go before it.
    fn lower_stmt_expr(&mut self, e: &ast::Expr, expected: Option<&ITy>) -> (Vec<Stmt>, Expr, ITy) {
        self.push_stmt();
        let (ex, ty) = self.lower_expr(e, expected);
        (self.pop_stmt(), ex, ty)
    }

    /// Begins a statement whose temporaries are bound before it.
    fn push_stmt(&mut self) {
        self.temps.push(Vec::new());
    }

    /// Ends the innermost statement: the `let`s of its temporaries.
    fn pop_stmt(&mut self) -> Vec<Stmt> {
        self.temps.pop().expect("temps frame")
    }

    /// Lowers `e`, evaluated zero or more times apart from its statement (a `while` condition,
    /// the right of `&&`/`||`, an arm, a closure body), keeping its borrowed temporaries in a
    /// block of its own.
    fn lower_scoped(&mut self, e: &ast::Expr, expected: Option<&ITy>) -> (Expr, ITy) {
        let (pre, ex, ty) = self.lower_stmt_expr(e, expected);
        self.scoped(pre, ex, ty, e.span)
    }

    /// `lower_scoped` of a `match` arm's body, or of what follows `??`, whose value is viewed
    /// where a view is expected (`unsize_arg`), as a block's tail is.
    fn lower_arm_body(&mut self, e: &ast::Expr, expected: &ITy) -> (Expr, ITy) {
        self.push_stmt();
        let (ex, ty) = self.lower_expr(e, Some(expected));
        let (ex, ty) = self.unsize_arg(expected, ex, ty);
        let pre = self.pop_stmt();
        self.scoped(pre, ex, ty, e.span)
    }

    /// `ex` after the `let`s `pre` of its temporaries, in a block of its own.
    fn scoped(&mut self, pre: Vec<Stmt>, ex: Expr, ty: ITy, at: Span) -> (Expr, ITy) {
        if pre.is_empty() {
            return (ex, ty);
        }
        let b = self.mk_block(pre, Some(Box::new(ex)), at, at);
        self.typed(ExprKind::Block(b), at, ty)
    }

    fn mark(&mut self) -> LowerMark {
        LowerMark {
            snap: self.infer.snapshot(),
            nodes: self.nodes,
            moved: self.caps.moved(),
            errors: (self.errors.len(), self.env.report.mark()),
            warnings: self.warnings.len(),
            binders: self.env.uses.binders_mark(),
            cap_names: self.cap_names.len(),
            made: self.made.len(),
            names: (self.next_h, self.next_p, self.next_b),
            closures: (self.fn_closures.len(), self.next_c),
            fn_bounds: self.fn_bounds.len(),
        }
    }

    fn rollback(&mut self, m: LowerMark) {
        self.infer.rollback_to(m.snap);
        self.expr_itys.truncate(m.nodes.exprs as usize);
        self.values.truncate(m.nodes.exprs);
        (self.per).truncate(self.item_id, m.nodes.exprs..self.nodes.exprs);
        self.errors.truncate(m.errors.0);
        self.env.report.rollback(m.errors.1);
        self.warnings.truncate(m.warnings);
        self.env.uses.rollback(m.binders);
        self.cap_names.truncate(m.cap_names);
        self.made.truncate(m.made);
        (self.next_h, self.next_p, self.next_b) = m.names;
        self.drop_fn_closures(m.closures.0);
        self.next_c = m.closures.1;
        self.fn_bounds.truncate(m.fn_bounds);
        self.nodes = m.nodes;
        self.caps.restore(m.moved);
    }

    /// Runs `f` for the errors it reports alone: they stay, with the ambiguous uses and
    /// unresolved names reported with them; everything else it lowered or recorded (nodes,
    /// inference, moves, closures, warnings) is undone. What an arm no value reaches is judged
    /// by (design decision 91): its code is checked, as Rust checks it, and never emitted.
    fn errors_only(&mut self, f: impl FnOnce(&mut Self)) {
        let m = self.mark();
        let (errors, env_mark) = m.errors;
        f(self);
        let own = self.errors.split_off(errors);
        let kept = self.env.report.keep_since(env_mark);
        self.rollback(m);
        self.errors.extend(own);
        self.env.report.restore(kept);
    }

    /// The fact `pick` takes from what was seen of `e`.
    fn seen<R>(&self, e: &ast::Expr, pick: impl Fn(&Seen) -> Option<R>) -> Option<R> {
        self.seen.get(&SeenKey::of(e)?)?.iter().find_map(pick)
    }

    /// Keeps fact `s` of `e`, found while `e`'s type held no unsolved variable.
    fn see(&mut self, e: &ast::Expr, s: Seen) {
        if let Some(key) = SeenKey::of(e) {
            self.seen.entry(key).or_default().push(s);
        }
    }

    /// Lowers `e` only so `f` can classify its type: `e` is lowered again where it is used, so
    /// everything this lowering recorded is undone (`env.nav` dedups its repeated entries), but
    /// for a local bound in the scope around it: sugar that binds a name pushes its own scope. A
    /// range `v[lo..hi]` is a place of type `[T]`, which only its borrow lowers to.
    fn peek<R>(&mut self, e: &ast::Expr, f: impl FnOnce(&Self, &ITy) -> R) -> R {
        #[cfg(test)]
        PEEKS.with(|p| p.set(p.get() + 1));
        let m = self.mark();
        self.push_stmt();
        let ty = match &e.kind {
            ast::ExprKind::Index {
                base,
                index: index @ ast::IndexArg::Range { .. },
            } => {
                let (_, lent) = self.lower_index_borrow(false, base, index, e.span, None);
                self.deref_ty(&lent)
            }
            _ => self.lower_place_or_expr(e).1,
        };
        let out = f(self, &ty);
        self.temps.pop();
        self.rollback(m);
        out
    }

    /// `e`, lowered already, as the operand `ast::ExprKind::Lowered` that lowers to it.
    fn lowered_ast(&mut self, e: Expr) -> ast::Expr {
        let span = e.span;
        self.lowered.push(Some(e));
        ast::Expr {
            kind: ast::ExprKind::Lowered(self.lowered.len() - 1),
            span,
        }
    }

    /// `p(args)`, a call the sugar elaborates to, whose callee no local or item shadows.
    fn prim_ast(p: ast::Prim, args: Vec<ast::Expr>, span: Span) -> ast::Expr {
        ast::Expr {
            kind: ast::ExprKind::Prim(p, args),
            span,
        }
    }

    /// A call of array built-in `op` the sugar elaborates to.
    fn array_ast(op: ArrayOp, args: Vec<ast::Expr>, span: Span) -> ast::Expr {
        Self::prim_ast(ast::Prim::Builtin(Builtin::Array(op)), args, span)
    }

    /// `name`, a path of one segment, as written at `span`.
    fn name_ast(name: &str, span: Span) -> ast::Expr {
        ast::Expr {
            kind: ast::ExprKind::Name(ast::Ident {
                name: name.to_string(),
                span,
            }),
            span,
        }
    }

    /// The view a `Buf<T>` place is passed as: `&base` (`&mut base` when `mutable`). A borrow of
    /// the buffer is reborrowed (`&*base`, `&mut *base`), except a shared one read under `&`.
    fn buf_view(base: &ast::Expr, view: View, mutable: bool) -> ast::Expr {
        let borrow = |inner: ast::Expr| ast::Expr {
            kind: ast::ExprKind::Borrow(mutable, Box::new(inner)),
            span: base.span,
        };
        match view.borrow {
            Some(false) if !mutable => base.clone(),
            Some(_) => borrow(ast::Expr {
                kind: ast::ExprKind::Unary(ast::UnOp::Deref, Box::new(base.clone())),
                span: base.span,
            }),
            None => borrow(base.clone()),
        }
    }

    pub fn lower_expr(&mut self, e: &ast::Expr, expected: Option<&ITy>) -> (Expr, ITy) {
        self.nested(e, |bl| bl.lower_expr_inner(e, expected))
    }

    /// Whether `t` is a `[u8; n]`, as far as inference knows it here.
    fn is_byte_array(&self, t: &ITy) -> bool {
        matches!(self.infer.shallow_resolve(t), ITy::Array(_, e)
            if self.infer.shallow_resolve(e).is_u8())
    }

    /// `e`, built by the sugar at a span no written expression has (a slice pattern's length
    /// and parts), lowered under a claim of that span: nothing there is marked a value.
    fn lower_sugar(&mut self, e: &ast::Expr, expected: Option<&ITy>) -> (Expr, ITy) {
        self.claimed(e.span, |bl| bl.lower_expr(e, expected))
    }

    /// `f` under a claim of `span`, so nothing it lowers at that span is marked a value.
    fn claimed<R>(&mut self, span: Span, f: impl FnOnce(&mut Self) -> R) -> R {
        let enclosing = self.claim.replace(span);
        let res = f(self);
        self.claim = enclosing;
        res
    }

    /// `f`, the lowering of `e`, one level deeper; `e` past `MAX_NESTING` levels is `S-Parse`.
    fn nested(&mut self, e: &ast::Expr, f: impl FnOnce(&mut Self) -> (Expr, ITy)) -> (Expr, ITy) {
        if self.depth >= MAX_NESTING {
            self.err(
                SRule::Parse,
                e.span,
                format!("nesting too deep: more than {MAX_NESTING} levels"),
            );
            let dummy = self.mk(ExprKind::Unit, e.span, ITy::Error);
            return (dummy, ITy::Error);
        }
        #[cfg(test)]
        LOWERS.with(|n| n.set(n.get() + 1));
        self.depth += 1;
        let res = self.valued(e, f);
        self.depth -= 1;
        res
    }

    /// `f`, the lowering of `e`, which claims `e`'s span and marks its result the value there
    /// (`surface::Values`) unless `e` is synthesized or an enclosing lowering claims that span.
    fn valued(&mut self, e: &ast::Expr, f: impl FnOnce(&mut Self) -> (Expr, ITy)) -> (Expr, ITy) {
        let adapter = synthesized(e);
        let enclosing = self.claim;
        if !adapter {
            self.claim = Some(e.span);
        }
        let res = f(self);
        self.claim = enclosing;
        if !adapter && enclosing != Some(e.span) && res.0.id.item == self.item_id {
            self.values.insert(res.0.id.local);
        }
        res
    }

    fn lower_expr_inner(&mut self, e: &ast::Expr, expected: Option<&ITy>) -> (Expr, ITy) {
        let span = e.span;

        match &e.kind {
            ast::ExprKind::Unit => self.typed(ExprKind::Unit, span, ITy::Unit),
            ast::ExprKind::Bool(b) => self.typed(ExprKind::Bool(*b), span, ITy::Bool),
            ast::ExprKind::Char(c) => self.typed(ExprKind::Char(*c), span, ITy::Char),
            ast::ExprKind::Str(s) => self.typed(ExprKind::Str(s.clone()), span, ITy::Str),
            // Where the expected type is an array's, the array of its bytes (surface.md §8).
            ast::ExprKind::ByteStr(b)
                if let Some(ITy::Borrow(Mutability::Shared, t, _)) =
                    expected.map(|t| self.infer.shallow_resolve(t))
                    && self.is_byte_array(t) =>
            {
                let array = byte_array(b, span);
                let kind = ast::ExprKind::Borrow(false, Box::new(array));
                self.lower_sugar(&ast::Expr { kind, span }, expected)
            }
            ast::ExprKind::Unary(ast::UnOp::Deref, inner)
                if let ast::ExprKind::ByteStr(b) = &inner.kind
                    && expected.is_some_and(|t| self.is_byte_array(t)) =>
            {
                self.lower_sugar(&byte_array(b, span), expected)
            }
            // A shared view of static bytes, borrowing nothing (decision 4298).
            ast::ExprKind::ByteStr(b) => self.typed(
                ExprKind::ByteStr(b.clone()),
                span,
                ITy::byte_view(Mutability::Shared),
            ),
            ast::ExprKind::Interp(parts) => self.lower_interp(parts, span, expected),
            ast::ExprKind::Int(..) | ast::ExprKind::Byte(_) => {
                let (n, suffix, byte) = match &e.kind {
                    ast::ExprKind::Int(n, suffix) => (*n, *suffix, false),
                    ast::ExprKind::Byte(b) => (u64::from(*b), None, true),
                    _ => unreachable!(),
                };
                let (n, suffix) = (&n, &suffix);
                let ty = match (suffix, expected.map(|t| self.infer.shallow_resolve(t))) {
                    (Some(it), _) => ITy::Fixed(*it),
                    (None, Some(ITy::Fixed(it))) => ITy::Fixed(*it),
                    (None, Some(ITy::Int)) => ITy::Int,
                    // No fixed-width or `Int` context: an integer variable, `Int` (`u8` for a
                    // byte literal) unless a later use fixes it.
                    (None, _) => self.infer.fresh_literal(span, byte),
                };
                let kind = match suffix {
                    Some(it) => ExprKind::IntLit(*n, Some(*it)),
                    None => match i64::try_from(*n) {
                        Ok(v) => ExprKind::Int(v),
                        Err(_) => ExprKind::IntLit(*n, None),
                    },
                };
                self.unify_expected(expected, &ty);
                self.typed(kind, span, ty)
            }
            ast::ExprKind::Float(digits, suffix) => {
                let ty = match (suffix, expected.map(|t| self.infer.shallow_resolve(t))) {
                    (Some(ft), _) => ITy::Float(*ft),
                    (None, Some(ITy::Float(ft))) => ITy::Float(*ft),
                    // A float variable, `f64` unless a later use fixes it.
                    (None, _) => self.infer.fresh_float_literal(span),
                };
                self.unify_expected(expected, &ty);
                self.typed(ExprKind::FloatLit(digits.clone(), *suffix), span, ty)
            }
            ast::ExprKind::Name(id) => match self.pass_named(id, expected) {
                Some(literal) => literal,
                None => self.lower_name(id, span, expected),
            },
            ast::ExprKind::Path(path) => self.lower_path(path, span, expected),
            ast::ExprKind::Const(core) => self.lower_const_use(core, span, expected),
            ast::ExprKind::Prim(ast::Prim::Builtin(Builtin::Array(op)), args) => {
                self.lower_array_prim(*op, args, span, expected)
            }
            // `replace(&mut v[i], x)` on a view element is the view's own replace.
            ast::ExprKind::Prim(ast::Prim::Builtin(Builtin::Replace), args) => {
                match self.lower_element_replace(args, span, expected) {
                    Some(out) => out,
                    None => {
                        self.lower_builtin_call(Builtin::Replace, None, None, args, span, expected)
                    }
                }
            }
            ast::ExprKind::Prim(ast::Prim::Builtin(b), args) => {
                self.lower_builtin_call(*b, None, None, args, span, expected)
            }
            ast::ExprKind::Prim(ast::Prim::Proved(b), args) => {
                self.lower_builtin_call(*b, None, Some(&[]), args, span, expected)
            }
            ast::ExprKind::Prim(ast::Prim::Std(f), args) => {
                self.lower_std_call(f, args, span, expected)
            }
            ast::ExprKind::Index { base, index } => {
                self.lower_byte_read(base, index, span, expected)
            }
            ast::ExprKind::ArrayRepeat { elem, len } => {
                self.lower_array_repeat(elem, len, span, expected)
            }
            ast::ExprKind::ArrayList(elems) => self.lower_core_array_list(elems, span, expected),
            ast::ExprKind::Field(base, field) => {
                self.lower_field(e, base, field, PlaceUse::Read, expected)
            }
            ast::ExprKind::Borrow(mutable, inner) => {
                self.lower_borrow(*mutable, inner, span, expected)
            }
            ast::ExprKind::Unary(ast::UnOp::Deref, inner) => {
                self.lower_deref(inner, PlaceUse::Read, span, expected)
            }
            ast::ExprKind::Unary(ast::UnOp::Not, inner) => self.lower_not(inner, span, expected),
            ast::ExprKind::Unary(ast::UnOp::Neg, inner) => self.lower_neg(inner, span, expected),
            ast::ExprKind::Binary(op, lhs, rhs) => self.lower_binary(*op, lhs, rhs, span, expected),
            ast::ExprKind::Assign { op, place, value } => {
                self.lower_assign(*op, place, value, span, expected)
            }
            ast::ExprKind::AsIndex(i) => self.lower_as_index(i, span),
            ast::ExprKind::Try(inner) => self.lower_try(inner, span, expected),
            ast::ExprKind::Coalesce {
                lhs,
                rhs,
                op,
                grouped,
            } => self.lower_coalesce(lhs, rhs, (*op, *grouped), span, expected),
            ast::ExprKind::If { cond, then, els } => {
                self.lower_if(cond, then, els.as_deref(), span, expected)
            }
            ast::ExprKind::Match {
                borrow,
                scrutinee,
                arms,
                form,
            } => {
                let borrow = borrow.map(Mutability::of);
                self.lower_match(borrow, scrutinee, arms, *form, span, expected)
            }
            ast::ExprKind::Loop { label, body } => {
                self.lower_loop(label.as_ref(), body, span, expected)
            }
            ast::ExprKind::While { label, cond, body } => {
                self.lower_while(label.as_ref(), cond, body, span, expected)
            }
            ast::ExprKind::WhileLet {
                label,
                borrow,
                scrutinee,
                arms,
            } => {
                let borrow = borrow.map(Mutability::of);
                self.lower_while_let(label.as_ref(), borrow, scrutinee, arms, span, expected)
            }
            ast::ExprKind::For {
                label,
                var,
                lo,
                hi,
                inclusive,
                body,
            } => self.lower_for(
                label.as_ref(),
                var,
                ForSource::Range {
                    lo,
                    hi,
                    inclusive: *inclusive,
                },
                body,
                span,
                expected,
            ),
            ast::ExprKind::FieldLoop { var, domain, body } => {
                self.lower_field_loop(var, domain, body, span, expected)
            }
            ast::ExprKind::ReflectField(base, f) => {
                self.lower_reflect_field(base, f, span, expected)
            }
            ast::ExprKind::ReflectLit { domain, clause } => {
                self.lower_reflect_lit(domain, clause.as_ref(), span, expected)
            }
            ast::ExprKind::ReflectMatch {
                borrow,
                scrutinee,
                arm,
            } => {
                self.lower_reflect_match(borrow.map(Mutability::of), scrutinee, arm, span, expected)
            }
            ast::ExprKind::ForEach {
                label,
                var,
                iter,
                body,
            } => self.lower_for_each(label.as_ref(), var, iter, body, span, expected),
            ast::ExprKind::ForZip {
                label,
                clauses,
                body,
            } => self.lower_for_zip(label.as_ref(), clauses, body, span, expected),
            ast::ExprKind::Range { lo, hi, inclusive } => {
                self.lower_range_value(lo, hi, *inclusive, span, expected)
            }
            ast::ExprKind::Block(b) => {
                let (block, ty) = self.lower_block(b, expected);
                self.typed(ExprKind::Block(block), span, ty)
            }
            ast::ExprKind::Wrapping(b) => {
                // `wrapping { … }`: the block, with `+`, `-`, `*` on fixed-width types as `+%`, `-%`, `*%`;
                // `/` and `%` inside are `S-Type`.
                let prev = std::mem::replace(&mut self.wrapping, true);
                self.made.push(Made::Wrapping { block: span });
                let (block, ty) = self.lower_block(b, expected);
                self.wrapping = prev;
                self.typed(ExprKind::Block(block), span, ty)
            }
            ast::ExprKind::Shield(b) => {
                let (block, ty) = self.lower_block(b, expected);
                self.typed(ExprKind::Shield(block), span, ty)
            }
            ast::ExprKind::Within(bound, b) => {
                let bound = lower_bound_expr(self.env, bound);
                let (block, ty) = self.lower_block(b, expected);
                self.typed(ExprKind::Within(bound, block), span, ty)
            }
            ast::ExprKind::Unsafe(b) => {
                // The `unsafe` keyword: S-Unsafe names it where the module may not hold one.
                let kw = Span {
                    hi: span.lo + "unsafe".len() as u32,
                    ..span
                };
                self.env.gate_unsafe(kw, "an `unsafe` block");
                let (block, ty) = self.lower_block(b, expected);
                self.typed(ExprKind::Unsafe(block), span, ty)
            }
            ast::ExprKind::With {
                binder,
                target,
                targs,
                caps,
                args,
                body,
            } => {
                let caps = self.written_caps(caps.as_deref());
                self.lower_with(
                    binder.as_ref(),
                    target,
                    targs.as_deref(),
                    caps.as_deref(),
                    args.as_deref(),
                    body,
                    span,
                    expected,
                )
            }
            // A closure literal where a `Box<dyn …>` is expected is boxed (surface.md §5).
            ast::ExprKind::Closure { .. }
                if matches!(
                    expected.map(|t| self.infer.shallow_resolve(t)),
                    Some(ITy::Dyn(..))
                ) =>
            {
                self.lower_dyn(None, e, span, expected)
            }
            ast::ExprKind::Closure {
                rparams,
                params,
                ret,
                row,
                body,
                moves,
            } => {
                if self.installs_in_row(row, body) {
                    return self.error_node(span);
                }
                let ret = ret.as_ref();
                match self.fn_bound(expected) {
                    Some(bound) => {
                        let lit = construct::ClosureLit {
                            rparams,
                            params,
                            ret,
                            row,
                            moves,
                            body,
                        };
                        self.lower_fn_closure(bound, lit, span, expected)
                    }
                    None => {
                        self.lower_closure(rparams, params, ret, row, moves, body, span, expected)
                    }
                }
            }
            ast::ExprKind::Dyn { mutable, closure } => {
                self.lower_dyn(Some(Mutability::of(*mutable)), closure, span, expected)
            }
            ast::ExprKind::StructLit { path, targs, init } => {
                self.lower_struct_lit(path, targs.as_deref(), init, None, span, expected)
            }
            // `(a, b)`: `std::tuple`'s `Tuple2 { _0: a, _1: b }` (decision 4486).
            ast::ExprKind::Tuple(elems) => {
                let Some(core) = super::ty::tuple_core(self.env, elems.len(), span) else {
                    for e in elems {
                        self.lower_expr(e, None);
                    }
                    return self.error_node(span);
                };
                let path = [ast::Ident {
                    name: core.to_string(),
                    span,
                }];
                let fields: Vec<ast::FieldInit> = (elems.iter().enumerate())
                    .map(|(i, e)| ast::FieldInit {
                        name: ast::Ident {
                            name: format!("_{i}"),
                            span: e.span,
                        },
                        value: e.clone(),
                    })
                    .collect();
                let init = ast::FieldInits { fields, base: None };
                self.lower_struct_lit(&path, None, &init, None, span, expected)
            }
            ast::ExprKind::New {
                cap,
                path,
                targs,
                init,
            } => {
                self.owner_as_cap(cap.as_slice(), span);
                let cap = cap.as_ref().map(|c| self.written_cap(c));
                self.lower_new(cap.as_ref(), path, targs.as_deref(), init, span, expected)
            }
            ast::ExprKind::Call {
                callee,
                targs,
                caps,
                args,
            } => {
                self.owner_as_cap(caps.as_deref().unwrap_or_default(), span);
                let caps = self.written_caps(caps.as_deref());
                self.lower_call(
                    callee,
                    targs.as_deref(),
                    caps.as_deref(),
                    args,
                    span,
                    expected,
                )
            }
            ast::ExprKind::MethodCall {
                recv,
                method,
                targs,
                args,
            } => self.lower_method_call(recv, method, targs.as_deref(), args, span, expected),
            ast::ExprKind::OnAbort(inner, guard) => {
                let (inner_expr, inner_ty) = self.lower_expr(inner, expected);
                let core_guard = match guard {
                    ast::Guard::Block(b) => {
                        let saved_moved = self.caps.moved();
                        let (gb, _) = self.lower_block(b, Some(&ITy::Unit));
                        self.caps.restore(saved_moved);
                        Guard::Block(gb)
                    }
                    ast::Guard::Canonical(id) => {
                        let name = self.var_name(id);
                        Guard::Canonical(name, id.span)
                    }
                };
                self.typed(
                    ExprKind::OnAbort(Box::new(inner_expr), core_guard),
                    span,
                    inner_ty,
                )
            }
            // `destroy x.f`: `{ let t = x.f; destroy t }`, the field moved out and ended.
            ast::ExprKind::Destroy { caps, place }
                if !matches!(place.kind, ast::ExprKind::Name(_)) =>
            {
                self.next_b += 1;
                let name = format!("__d{}", self.next_b);
                self.made.push(Made::Temp {
                    name: name.clone(),
                    of: place.span,
                });
                let bind = ast::Stmt::Let {
                    name: ast::Ident {
                        name: name.clone(),
                        span: place.span,
                    },
                    ty: None,
                    init: (**place).clone(),
                    span: place.span,
                };
                let end = ast::ExprKind::Destroy {
                    caps: caps.clone(),
                    place: Box::new(Self::name_ast(&name, place.span)),
                };
                let block = ast::Block {
                    stmts: vec![bind],
                    tail: Some(Box::new(ast::Expr { kind: end, span })),
                    span,
                    end: span,
                };
                let kind = ast::ExprKind::Block(block);
                self.lower_expr(&ast::Expr { kind, span }, expected)
            }
            ast::ExprKind::Destroy { caps, place } => {
                let ast::ExprKind::Name(var) = &place.kind else {
                    unreachable!("any other place is bound first")
                };
                let vname = self.var_name(var);
                self.caps.mark_moved(&vname);
                let core_caps = self.written_caps(caps.as_deref());
                self.typed(
                    ExprKind::Destroy {
                        caps: core_caps,
                        var: vname,
                    },
                    span,
                    ITy::Unit,
                )
            }
            ast::ExprKind::Forget(var) => {
                let vname = self.var_name(var);
                self.caps.mark_moved(&vname);
                self.typed(ExprKind::Forget(vname), span, ITy::Unit)
            }
            ast::ExprKind::Discard(var) => {
                let local_ty = self.lookup_local(self.local_key(var));
                let vname = self.var_name(var);
                self.caps.mark_moved(&vname);
                let out = self.typed(ExprKind::Discard(vname), span, ITy::Unit);
                if let Some(t) = local_ty {
                    self.per.discards.insert(out.0.id, (t, var.name.clone()));
                }
                out
            }
            ast::ExprKind::Resume(k, val) => {
                let kname = self.var_name(k);
                let cont_ty = self.use_local(k).map(|l| self.infer.resolve(&l.ty));
                let val_exp = match cont_ty {
                    Some(ITy::Cont(inner, _)) => Some(*inner),
                    _ => None,
                };
                let (val_expr, val_ty) = self.lower_expr(val, val_exp.as_ref());
                if let Some(ve) = &val_exp {
                    self.infer.unify(ve, &val_ty);
                }
                let res_ty = match &self.clause_ctx {
                    Some(c) => c.answer_ty.clone(),
                    None => ITy::Unit,
                };
                self.unify_expected(expected, &res_ty);
                self.typed(ExprKind::Resume(kname, Box::new(val_expr)), span, res_ty)
            }
            ast::ExprKind::Cancel(k) => {
                let kname = self.var_name(k);
                self.typed(ExprKind::Cancel(kname), span, ITy::Unit)
            }
            ast::ExprKind::Par { cap, var, n, body } => {
                // The width is evaluated before the branches; the index takes its type.
                let (width, width_ty) = self.lower_expr(n, None);
                if matches!(self.infer.shallow_resolve(&width_ty), ITy::Var(_))
                    && !self.infer.is_literal(&width_ty)
                {
                    self.err(SRule::Type, n.span, "`par` width type is unknown; annotate");
                }
                let index_ty = self.infer.shallow_resolve(&width_ty).clone();
                self.use_cap(&cap.name, cap.span);
                let core_cap = (self.caps.lookup_by_name(&cap.name))
                    .map_or_else(|| cap.name.clone(), |c| c.arg_kind.to_string());
                self.push_scope();
                let var_core = self.bind_local(&var.name, Some(var.span), index_ty);
                let (b, b_ty) = self.lower_block_in_current_scope(body, Some(&ITy::Unit));
                self.infer.unify(&ITy::Unit, &b_ty);
                self.pop_scope();
                self.typed(
                    ExprKind::Par {
                        cap: core_cap,
                        cap_span: cap.span,
                        var: var_core,
                        n: Box::new(width),
                        body: b,
                    },
                    span,
                    ITy::Unit,
                )
            }
            ast::ExprKind::Return(val) => {
                let ret_ty = self.ret_ty.clone();
                let (core_val, _) = self.lower_exit_value(val.as_deref(), Some(&ret_ty));
                self.typed(ExprKind::Return(core_val), span, ITy::Never)
            }
            ast::ExprKind::Break(label, val) => {
                let core = self.exit_label(label.as_ref());
                let target = (self.exited_loop(label.as_ref())).map(|li| li.break_ty.clone());
                let (core_val, ty) = self.lower_exit_value(val.as_deref(), target.as_ref());
                if !matches!(self.infer.shallow_resolve(&ty), ITy::Never)
                    && let Some(li) = self.exited_loop(label.as_ref())
                {
                    li.broken = true;
                }
                self.typed(ExprKind::Break(core, core_val), span, ITy::Never)
            }
            ast::ExprKind::Continue(label) => {
                self.exited_loop(label.as_ref());
                let core = self.exit_label(label.as_ref());
                self.typed(ExprKind::Continue(core), span, ITy::Never)
            }
            ast::ExprKind::Hole(h) => {
                // The type the context determines by the end of the body, if any (finalize):
                // a hole asks for its type and never demands an annotation.
                let ty = self.expected_or_fresh(expected, span);
                self.typed(ExprKind::Hole(h.clone(), None), span, ty)
            }
            ast::ExprKind::Uninit => {
                // `let x: T;`: the declared type fixes the type of the `uninit` initialiser.
                let ty = self.expected_or_fresh(expected, span);
                self.typed(ExprKind::Uninit, span, ty)
            }
            ast::ExprKind::Lowered(i) => {
                let lowered = (self.lowered[*i].take()).expect("a lowered operand is used once");
                while let Some(None) = self.lowered.last() {
                    self.lowered.pop();
                }
                let ty = self.ity(lowered.id).clone();
                self.unify_expected(expected, &ty);
                (lowered, ty)
            }
        }
    }

    /// The Core W name of the type `Self` names in an `impl`, under which its methods, consts
    /// and variants are (`Stack` in `impl<T> Stack<T>`); none outside an `impl` and in a trait's
    /// provided method, where `Self` is a parameter.
    pub(super) fn self_head(&self) -> Option<String> {
        ty_head(&ITy::from_ty(self.self_ty.as_ref()?)).map(str::to_string)
    }

    /// `env.resolve_variant_path`, with `Self::V` the variant `V` of the enum `Self` names in an
    /// `impl` of one, as `E::V` written out is.
    pub(super) fn resolve_variant_path(&mut self, path: &[ast::Ident]) -> Option<(String, String)> {
        match path {
            [s, v] if s.name == "Self" => self.env.type_variant(&self.self_head()?, v),
            _ => self.env.resolve_variant_path(path),
        }
    }

    /// `env.resolve_item_path`, with `Self::x` the method, const or variant `x` of the type
    /// `Self` names in an `impl`, as `T::x` written out is; `S-Name` outside an `impl` or trait,
    /// where `Self` names nothing, and in a trait's provided method for an `x` the trait does
    /// not declare (the callers take those first).
    pub(super) fn resolve_item_path(&mut self, path: &[ast::Ident]) -> Option<ast::Ident> {
        let [s, last] = path else {
            return self.env.resolve_item_path(path);
        };
        if s.name != "Self" {
            return self.env.resolve_item_path(path);
        }
        let (span, msg) = match (&self.self_ty, self.self_head()) {
            (_, Some(head)) => return self.env.type_member(s.span.file, &head, "Self", last),
            (None, _) => (
                s.span,
                "`Self` names the type of the enclosing `impl` or trait, and is meaningful only inside one".to_string(),
            ),
            (Some(_), None) => (
                last.span,
                format!("type `Self` has no method or const `{}`", last.name),
            ),
        };
        self.err(SRule::Name, span, msg);
        None
    }

    /// `&e`, `&mut e`: an index borrow is the views' sugar; a borrow of a non-place is of a
    /// temporary bound before the statement, and so is `*e`'s operand (surface.md §5).
    fn lower_borrow(
        &mut self,
        mutable: bool,
        inner: &ast::Expr,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        if let ast::ExprKind::Index { base, index } = &inner.kind {
            // No element is a slice: where a view is expected, an element that has one is viewed
            // (`unsize_arg`).
            let expected = expected.filter(|t| {
                let element = matches!(index, ast::IndexArg::Elem(_));
                !(element
                    && matches!(self.infer.shallow_resolve(t), ITy::Borrow(_, t, _)
                        if matches!(self.infer.shallow_resolve(t), ITy::Slice(_))))
            });
            return self.lower_index_borrow(mutable, base, index, span, expected);
        }
        if let Some(out) = self.lower_array_unsize(mutable, inner, span, expected) {
            return out;
        }
        // No value is a slice: where a view is expected, what `inner` makes is viewed.
        let inner_exp = match expected.map(|t| self.infer.shallow_resolve(t)) {
            Some(ITy::Borrow(_, t, _))
                if !matches!(inner.kind, ast::ExprKind::Try(_))
                    || !matches!(self.infer.shallow_resolve(t), ITy::Slice(_)) =>
            {
                Some((**t).clone())
            }
            _ => None,
        };
        let m = Mutability::of(mutable);
        let (inner_expr, inner_ty) =
            self.lower_place(inner, PlaceUse::Borrow(m), inner_exp.as_ref());
        self.place_elem = None;
        let inner_expr = self.borrow_operand(m, inner_expr, &inner_ty, inner.span);
        let ty = ITy::Borrow(m, Box::new(inner_ty), None);
        self.unify_expected(expected, &ty);
        self.typed(ExprKind::Borrow(m, Box::new(inner_expr)), span, ty)
    }

    /// `e`, of type `ty`, as the operand of a borrow: a constant of a frozen type under `&` as it
    /// is, whose borrow is the static's (`Expr::is_static`), and any other non-place bound to a
    /// temporary (`hoist_borrowed_temp`).
    pub(super) fn borrow_operand(&mut self, m: Mutability, e: Expr, ty: &ITy, span: Span) -> Expr {
        let made = !m.is_mut()
            && e.is_static(&|n| self.env.decls.is_variant(n))
            && (e.is_empty_array() || self.is_frozen(ty, &mut Vec::new()));
        match made {
            true => e,
            false => self.hoist_borrowed_temp(e, ty, span),
        }
    }

    /// Whether `ty` is frozen (core.md W-Const clause 1) as far as inference knows it here: a
    /// literal still open is a number; any other type not known yet is not.
    fn is_frozen(&self, ty: &ITy, seen: &mut Vec<ITy>) -> bool {
        let ty = self.infer.resolve(ty);
        match &ty {
            ITy::Unit
            | ITy::Int
            | ITy::Bool
            | ITy::Char
            | ITy::Str
            | ITy::Fixed(_)
            | ITy::Float(_) => true,
            ITy::Var(_) => self.infer.is_literal(&ty) || self.infer.is_float_literal(&ty),
            ITy::Array(_, t) => self.is_frozen(t, seen),
            ITy::Borrow(Mutability::Shared, t, _) => match &**t {
                ITy::Slice(t) => matches!(**t, ITy::Fixed(IntTy::U8)),
                _ => false,
            },
            ITy::Named(n, _, args) => {
                if seen.contains(&ty) {
                    return true;
                }
                let (tparams, fields): (_, Vec<Ty>) =
                    match (self.env.decls.struct_decl(n), self.env.decls.enum_decl(n)) {
                        (Some(s), _) if s.destr == Destr::Forget && s.drop.is_none() => {
                            let fields = s.fields.iter().map(|f| f.ty.clone()).collect();
                            (s.tparams.clone(), fields)
                        }
                        (None, Some(e)) if e.destr == Destr::Forget => {
                            let fields = e.variants.iter().flat_map(|v| &v.fields);
                            (e.tparams.clone(), fields.map(|(t, _)| t.clone()).collect())
                        }
                        _ => return false,
                    };
                let sub: Vec<(String, ITy)> = (TypeParam::types(&tparams))
                    .map(|p| p.name.clone())
                    .zip(args.iter().cloned())
                    .collect();
                seen.push(ty.clone());
                (fields.iter()).all(|t| self.is_frozen(&subst_ty_to_ity(t, &sub), seen))
            }
            _ => false,
        }
    }

    /// The operand of a borrow or of a deref, or a new owner an owned struct's literal takes
    /// (core.md R-Home clause 20): a non-place is bound to a temporary before the statement
    /// (surface.md §5). The operands written before it are bound ahead of it where the program
    /// could tell, once the body is whole (`drops::order`).
    fn hoist_borrowed_temp(&mut self, e: Expr, ty: &ITy, span: Span) -> Expr {
        if self.is_local_place(&e) {
            return e;
        }
        // Of a field of a temporary the whole temporary is bound, and the field is a place of
        // it: binding the projection would drop the rest of it at the `let`. A `const`'s rest
        // needs no drop (W-Const clause 1), so a field of one is bound itself (`&TABLE.xs`).
        if const_path(&e).is_none()
            && let ExprKind::Field(base, field) = e.kind
        {
            let (base_ty, base_span) = (self.ity(base.id).clone(), base.span);
            let base = self.hoist_borrowed_temp(*base, &base_ty, base_span);
            return Expr {
                kind: ExprKind::Field(Box::new(base), field),
                ..e
            };
        }
        self.bind_value_temp(e, ty, span)
    }

    /// Whether `e` is a place a borrow may take as it is: not a nullary variant, which Core W
    /// writes as a name.
    fn is_local_place(&self, e: &Expr) -> bool {
        e.is_place() && !matches!(&e.kind, ExprKind::Var(n) if self.env.decls.is_variant(n))
    }

    /// The closure-trait arguments of this body's closure literal whose struct `target` is, as
    /// inference has them now; `None` for any other target.
    fn closure_trait_args(&self, target: &Ty) -> Option<Vec<ITy>> {
        let Ty::Named(name, ..) = target else {
            return None;
        };
        (self.fn_closures.iter())
            .find(|p| &p.name == name)
            .map(|p| p.args.clone())
    }

    /// `*e` under `use_`: a deref, or `gen_get[pa](g)` on `g: Gen<T> in p` (surface.md §10).
    fn lower_deref(
        &mut self,
        inner: &ast::Expr,
        use_: PlaceUse,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let inner_use = self.deref_operand_use(inner, use_);
        let (inner_expr, inner_ty) = self.lower_place(inner, inner_use, None);
        if let ITy::Gen(_, elem_ty) = self.infer.shallow_resolve(&inner_ty) {
            let out_ty = self.infer.resolve(elem_ty);
            let cap = self.resolve_panic_cap(span);
            self.unify_expected(expected, &out_ty);
            let call = ExprKind::Call {
                callee: Builtin::Gen(GenOp::Get).name().to_string(),
                targs: Vec::new(),
                caps: cap.into_iter().collect(),
                args: vec![inner_expr],
            };
            return self.typed(call, span, out_ty);
        }
        let inner_expr = self.hoist_borrowed_temp(inner_expr, &inner_ty, inner.span);
        let deref_ty = self.deref_ty(&inner_ty);
        self.unify_expected(expected, &deref_ty);
        self.typed(
            ExprKind::Deref(Box::new(inner_expr), Vec::new()),
            span,
            deref_ty,
        )
    }

    /// The use `*p` under `use_` makes of `p`: an exclusive one goes through a `&mut T` or a
    /// `Box<T>` exclusively, as Rust's `DerefMut` does, so an index step on `p`'s path takes its
    /// container `&mut`; any other use, or any other pointer (`&T`, `Rc`, `Gen`), reads `p`. A `p`
    /// with no index step on its path is read unlooked at: no use reaches into it, and a peek
    /// there would lower a chain of calls twice per link (`p` a call `v[0].g()`).
    fn deref_operand_use(&mut self, p: &ast::Expr, use_: PlaceUse) -> PlaceUse {
        if !use_.exclusive() || !indexed_place(p) {
            return PlaceUse::Read;
        }
        let unique = self.peek(p, |bl, t| {
            matches!(
                bl.infer.shallow_resolve(t),
                ITy::Borrow(Mutability::Mut, ..) | ITy::Boxed(..)
            )
        });
        if unique { use_ } else { PlaceUse::Read }
    }

    /// `e`, the field `base.field`, under `use_`: a binder query, else the field of `base`
    /// lowered for the same use (`lower_field_base`).
    fn lower_field(
        &mut self,
        e: &ast::Expr,
        base: &ast::Expr,
        field: &ast::Ident,
        use_: PlaceUse,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let span = e.span;
        if let Some(q) = self.lower_binder_query(base, field, span, expected) {
            return q;
        }
        let (base_expr, base_ty) = self.lower_field_base(base, use_);
        let ft = match &base_expr.kind {
            ExprKind::Var(x) if x == "self" && self.state_hidden => {
                let field = &field.name;
                let msg = format!(
                    "a closure passed for an `Fn` bound cannot name the `self` of a handler or a `drop` block, whose state is no value it could capture: bind the field before the closure and name that, `let {field} = self.{field};` (`&self.{field}` or `&mut self.{field}` where it is not `copy`)"
                );
                self.err(SRule::Type, span, msg);
                ITy::Error
            }
            ExprKind::Var(x) if x == "self" && self.self_ty.is_none() => {
                let ft = self.state_field_ty(&field.name, field.span);
                if matches!(ft, ITy::Error) {
                    let msg = format!("the handler has no field `{}`", field.name);
                    self.env.report.no_field(span, msg);
                }
                ft
            }
            _ => {
                let ft = self.project_field_ty(&base_ty, &field.name, field.span);
                if matches!(ft, ITy::Error) {
                    self.note_no_field(&base_ty, field, span);
                }
                ft
            }
        };
        self.unify_expected(expected, &ft);
        self.typed(
            ExprKind::Field(Box::new(base_expr), field.name.clone()),
            span,
            ft,
        )
    }

    /// Notes that a value of type `base` has no field `field`, read at `span` (`no_field`),
    /// unless its type is unknown, whose own error says why.
    fn note_no_field(&mut self, base: &ITy, field: &ast::Ident, span: Span) {
        let mut t = self.infer.shallow_resolve(base);
        while let ITy::Borrow(_, inner, _)
        | ITy::Rc(_, _, inner)
        | ITy::RRef(_, inner)
        | ITy::Boxed(_, inner) = t
        {
            t = self.infer.shallow_resolve(inner);
        }
        if matches!(t, ITy::Error | ITy::Var(..)) {
            return;
        }
        let msg = match t {
            ITy::Named(n, ..) if self.env.decls.is_struct(n) => {
                let shown = self.env.scope.declared_name(n);
                format!("`{shown}` has no field `{}`", field.name)
            }
            _ => match self.infer.zonk(t) {
                Ok(t) => format!("`{t}` has no fields"),
                Err(_) => format!("this value has no field `{}`", field.name),
            },
        };
        self.env.report.no_field(span, msg);
    }

    /// The base of a field access under `use_`: an element `v[i]` in place
    /// (`lower_elem_in_place`); `g` and `*g` on `g: Gen<T> in p` are its node, used in place
    /// under the generation check, `*[pa] g` (surface.md §10).
    fn lower_field_base(&mut self, base: &ast::Expr, use_: PlaceUse) -> (Expr, ITy) {
        if let ast::ExprKind::Index { base: b, .. } = &base.kind
            && let Some(out) = self.lower_elem_in_place(base, b, use_)
        {
            return out;
        }
        let deref = match &base.kind {
            ast::ExprKind::Unary(ast::UnOp::Deref, g) => Some(&**g),
            _ => None,
        };
        let (e, t) = match deref {
            Some(g) => {
                let g_use = self.deref_operand_use(g, use_);
                self.lower_place(g, g_use, None)
            }
            None => self.lower_place(base, use_, None),
        };
        if let ITy::Gen(_, elem_ty) = self.infer.shallow_resolve(&t) {
            let node_ty = self.infer.resolve(elem_ty);
            let cap = self.resolve_panic_cap(base.span);
            let node = ExprKind::Deref(Box::new(e), cap.into_iter().collect());
            return self.typed(node, base.span, node_ty);
        }
        if deref.is_none() {
            // A field read through a reference that is no place: the reference is bound first.
            let e = match self.infer.shallow_resolve(&t) {
                ITy::Borrow(..) => self.hoist_borrowed_temp(e, &t, base.span),
                _ => e,
            };
            return (e, t);
        }
        let e = self.hoist_borrowed_temp(e, &t, base.span);
        let deref_ty = self.deref_ty(&t);
        self.typed(
            ExprKind::Deref(Box::new(e), Vec::new()),
            base.span,
            deref_ty,
        )
    }

    /// Index step `elem`, `b[i]`, of a place under `use_`, in place: `*__bN`, `__bN` the element
    /// borrow `&b[i]` (`&mut b[i]` under an exclusive use) bound to a temporary, so the place is
    /// projected from a place and no element is copied: an array's or a slice's element, a
    /// `Buf`'s non-`copy` one, and any `Buf`'s under a use other than a read (surface.md §10).
    /// `None` for a read of a `copy` element of a `Buf`, which is copied, and for bytes. An
    /// exclusive use's borrow is kept for a compound assignment's read of the same place
    /// (`place_elem`).
    fn lower_elem_in_place(
        &mut self,
        elem: &ast::Expr,
        b: &ast::Expr,
        use_: PlaceUse,
    ) -> Option<(Expr, ITy)> {
        if let Some((at, name, t)) = self.place_elem.clone()
            && at == elem.span
        {
            let var = self.mk(ExprKind::Var(name), elem.span, t.clone());
            let deref_ty = self.deref_ty(&t);
            let deref = ExprKind::Deref(Box::new(var), Vec::new());
            return Some(self.typed(deref, elem.span, deref_ty));
        }
        let in_place = match self.view_of(b).shape {
            types::Shape::Array { .. } | types::Shape::Slice => true,
            types::Shape::Buf { copy_elem } => use_ != PlaceUse::Read || !copy_elem,
            _ => false,
        };
        if !in_place {
            return None;
        }
        let exclusive = use_.exclusive();
        let borrowed = ast::Expr {
            kind: ast::ExprKind::Borrow(exclusive, Box::new(elem.clone())),
            span: elem.span,
        };
        let (e, t) = self.lower_expr(&borrowed, None);
        let var = self.hoist_borrowed_temp(e, &t, elem.span);
        if exclusive && let ExprKind::Var(name) = &var.kind {
            self.place_elem = Some((elem.span, name.clone(), t.clone()));
        }
        let deref_ty = self.deref_ty(&t);
        let deref = ExprKind::Deref(Box::new(var), Vec::new());
        Some(self.typed(deref, elem.span, deref_ty))
    }

    /// Binds value `e` to a temporary before the statement.
    fn bind_value_temp(&mut self, e: Expr, ty: &ITy, span: Span) -> Expr {
        self.next_b += 1;
        let name = format!("__b{}", self.next_b);
        self.made.push(Made::Temp {
            name: name.clone(),
            of: e.span,
        });
        let var = self.mk(ExprKind::Var(name.clone()), span, ty.clone());
        let pre = self.temps.last_mut().expect("temps frame");
        pre.push(Stmt::Let {
            name,
            ty: None,
            ty_span: Span::default(),
            init: e,
            span,
        });
        var
    }

    /// `(p, q) = e`: `{ let (__b1, __b2) = e; p = __b1; q = __b2; }`, `e` evaluated whole before
    /// the first place is written.
    fn lower_tuple_assign(
        &mut self,
        places: &[ast::Expr],
        value: &ast::Expr,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let mut binders = Vec::with_capacity(places.len());
        let mut stmts = Vec::with_capacity(places.len() + 1);
        for p in places {
            if matches!(&p.kind, ast::ExprKind::Name(n) if n.name == "_") {
                binders.push(ast::Pattern::Wildcard(p.span));
                continue;
            }
            self.next_b += 1;
            let part = ast::Ident {
                name: format!("__b{}", self.next_b),
                span: p.span,
            };
            binders.push(ast::Pattern::Binder(part.clone()));
            stmts.push(ast::Stmt::Expr(ast::Expr {
                kind: ast::ExprKind::Assign {
                    op: ast::AssignOp::Set,
                    place: Box::new(p.clone()),
                    value: Box::new(ast::Expr {
                        kind: ast::ExprKind::Name(part),
                        span: p.span,
                    }),
                },
                span: p.span,
            }));
        }
        let taken = ast::Stmt::LetPat {
            pattern: ast::Pattern::Tuple(binders, span),
            ty: None,
            init: value.clone(),
            els: None,
            span,
        };
        stmts.insert(0, taken);
        let block = ast::Block {
            stmts,
            tail: None,
            span,
            end: span,
        };
        let e = ast::Expr {
            kind: ast::ExprKind::Block(block),
            span,
        };
        self.lower_expr(&e, expected)
    }

    /// `place = value`, `place op= value` (as `place = place op value`); a byte or buffer index
    /// place is the views' sugar, and `*g = v` on `g: Gen<T> in p` is `gen_set[pa](g, v)`
    /// (surface.md §10).
    fn lower_assign(
        &mut self,
        op: ast::AssignOp,
        place: &ast::Expr,
        value: &ast::Expr,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        if let ast::ExprKind::Tuple(places) = &place.kind
            && matches!(op, ast::AssignOp::Set)
        {
            return self.lower_tuple_assign(places, value, span, expected);
        }
        if let ast::ExprKind::Index { base, index } = &place.kind {
            return self.lower_byte_assign(op, base, index, value, span, expected);
        }
        if let Some(out) = self.lower_array_field_assign(op, place, value, span, expected) {
            return out;
        }
        // A field of an element, `v[i].f = x`, binds its value first (below); a compound
        // assignment's read reuses the place's `&mut v[i]`.
        let mut fields = place;
        while let ast::ExprKind::Field(b, _) = &fields.kind {
            fields = b;
        }
        let element =
            !std::ptr::eq(fields, place) && matches!(fields.kind, ast::ExprKind::Index { .. });
        if let Some(bin_op) = compound_op(op) {
            if !element && !views::read_again(place) {
                return self.lower_compound_once(bin_op, place, value, span);
            }
            let (place_expr, place_ty) = self.lower_place(place, PlaceUse::Assign, None);
            let (rhs_expr, _) = self.lower_binary(bin_op, place, value, span, Some(&place_ty));
            self.place_elem = None;
            let assign = ExprKind::Assign(Box::new(place_expr), Box::new(rhs_expr));
            return self.typed(assign, span, ITy::Unit);
        }
        // As Rust evaluates an assignment, the value before the place: `v[i].f = x` binds `x`
        // first and takes the place's `&mut v[i]` after the value's reads, which a shared borrow
        // there would otherwise end (R-Loan clause 14).
        if element {
            let (val_expr, val_ty) = self.lower_expr(value, None);
            let val = self.bind_value_temp(val_expr, &val_ty, value.span);
            let (place_expr, place_ty) = self.lower_place(place, PlaceUse::Assign, None);
            self.place_elem = None;
            let (val, val_ty) = self.weaken_arg(&place_ty, &[], val, val_ty);
            self.infer.unify(&place_ty, &val_ty);
            let assign = ExprKind::Assign(Box::new(place_expr), Box::new(val));
            return self.typed(assign, span, ITy::Unit);
        }
        let (place_expr, place_ty) = match &place.kind {
            ast::ExprKind::Unary(ast::UnOp::Deref, g_ast) => {
                let saved_moved = self.caps.moved();
                let g_use = self.deref_operand_use(g_ast, PlaceUse::Assign);
                let (g_expr, g_ty) = self.lower_place(g_ast, g_use, None);
                if let ITy::Gen(_, elem_ty) = self.infer.shallow_resolve(&g_ty) {
                    let elem_ty = (**elem_ty).clone();
                    return self.lower_gen_set(g_expr, elem_ty, value, span, expected);
                }
                // `*g` on anything else is the place `lower_deref` builds; a `g` that is no
                // place, `*(&mut v[i]) = x`, is bound to a temporary first (surface.md §5).
                let g_expr = self.hoist_borrowed_temp(g_expr, &g_ty, g_ast.span);
                let deref_ty = self.deref_ty(&g_ty);
                let deref = self.mk(
                    ExprKind::Deref(Box::new(g_expr), Vec::new()),
                    place.span,
                    deref_ty.clone(),
                );
                if deref.is_place() {
                    self.caps.restore(saved_moved);
                }
                (deref, deref_ty)
            }
            _ => {
                // A local assigned whole is written, not read.
                let whole = match &place.kind {
                    ast::ExprKind::Name(n) => self.local(&n.name).and_then(|l| l.id),
                    _ => None,
                };
                let was_read = whole.map(|b| self.env.uses.is_read(b));
                let lowered = self.lower_place(place, PlaceUse::Assign, None);
                self.place_elem = None;
                if let (Some(b), Some(was)) = (whole, was_read) {
                    self.env.uses.assign(b, place.span, was);
                }
                lowered
            }
        };
        let (val_expr, val_ty) = self.lower_expr(value, Some(&place_ty));
        let (val_expr, val_ty) = self.weaken_arg(&place_ty, &[], val_expr, val_ty);
        self.infer.unify(&place_ty, &val_ty);
        if let ExprKind::Var(x) = &place_expr.kind {
            self.caps.mark_reinit(x);
        }
        self.typed(
            ExprKind::Assign(Box::new(place_expr), Box::new(val_expr)),
            span,
            ITy::Unit,
        )
    }

    /// `place op= value` whose place holds a call, `*at(&mut v, i) += x`: the value is bound,
    /// then the place lowered, what its calls yield in temporaries, and read again as the path
    /// that leaves (`place_ast`), so each call runs once.
    fn lower_compound_once(
        &mut self,
        bin_op: ast::BinOp,
        place: &ast::Expr,
        value: &ast::Expr,
        span: Span,
    ) -> (Expr, ITy) {
        let (val_expr, val_ty) = self.lower_expr(value, None);
        let val = self.bind_value_temp(val_expr, &val_ty, value.span);
        let (place_expr, place_ty) = self.lower_place(place, PlaceUse::Assign, None);
        self.place_elem = None;
        self.push_scope();
        let val = self.place_ast(&val, value.span).expect("a temporary");
        let rhs = match self.place_ast(&place_expr, place.span) {
            Some(again) => {
                self.lower_binary(bin_op, &again, &val, span, Some(&place_ty))
                    .0
            }
            // No place: Core W says so of the assignment.
            None => self.error_node(span).0,
        };
        self.pop_scope();
        let assign = ExprKind::Assign(Box::new(place_expr), Box::new(rhs));
        self.typed(assign, span, ITy::Unit)
    }

    /// The type `expected` resolves to, or a fresh variable when there is none or it is `!`/`Error`.
    fn expected_or_fresh(&mut self, expected: Option<&ITy>, span: Span) -> ITy {
        match expected.map(|t| self.infer.shallow_resolve(t)) {
            Some(t) if !matches!(t, ITy::Never | ITy::Error) => t.clone(),
            _ => self.infer.fresh_var(span, false),
        }
    }

    /// Lowers a place operand read (`lower_place`'s `Read`).
    fn lower_place_or_expr(&mut self, e: &ast::Expr) -> (Expr, ITy) {
        self.lower_place(e, PlaceUse::Read, None)
    }

    /// Lowers `e` for `use_`: a place (`x`, `p.f`, `p.0`, `*p`, `p[i]` and their compositions),
    /// or any other expression. It is the one lowering of a place: it hands the use to each step
    /// of the path that needs it, so an index step takes its container as the use does
    /// (`lower_elem_in_place`) and a deref its pointer (`deref_operand_use`). A place lowered
    /// marks no root region owner moved.
    fn lower_place(
        &mut self,
        e: &ast::Expr,
        use_: PlaceUse,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let saved_moved = self.caps.moved();
        let res = match &e.kind {
            ast::ExprKind::Field(base, field) => {
                self.nested(e, |bl| bl.lower_field(e, base, field, use_, expected))
            }
            ast::ExprKind::Unary(ast::UnOp::Deref, inner) => {
                self.nested(e, |bl| bl.lower_deref(inner, use_, e.span, expected))
            }
            ast::ExprKind::Index { base, .. } if use_ != PlaceUse::Read => {
                match self.lower_elem_in_place(e, base, use_) {
                    Some(out) => out,
                    None => self.lower_expr(e, expected),
                }
            }
            _ => self.lower_expr(e, expected),
        };
        if res.0.is_place() {
            self.caps.restore(saved_moved);
        }
        res
    }

    /// Resolves a variable identifier in a consuming/guard form, mapping `self` to `SELF_PARAM` in
    /// methods; a local it names is recorded as a use of its binder.
    fn var_name(&mut self, id: &ast::Ident) -> String {
        let local = match self.local_key(id) {
            SELF_PARAM => self.local(SELF_PARAM).cloned(),
            _ => self.use_local(id),
        };
        local.map_or_else(|| id.name.clone(), |l| l.core)
    }

    /// The name `id` is bound under: a method's receiver `self` is `SELF_PARAM`.
    fn local_key<'n>(&self, id: &'n ast::Ident) -> &'n str {
        if id.name == "self" && self.in_method {
            SELF_PARAM
        } else {
            &id.name
        }
    }

    fn deref_ty(&self, ty: &ITy) -> ITy {
        match self.infer.shallow_resolve(ty) {
            ITy::Borrow(_, inner, _)
            | ITy::Rc(_, _, inner)
            | ITy::RRef(_, inner)
            | ITy::Boxed(_, inner) => (**inner).clone(),
            resolved @ (ITy::Error | ITy::Never) => resolved.clone(),
            _ => ITy::Error,
        }
    }

    /// Whether a type is `copy`. An unresolved variable is not: the general elaboration needs no
    /// bound, so the answer only picks between two correct forms.
    fn ity_is_copy(&self, ty: &ITy) -> bool {
        match self.infer.shallow_resolve(ty) {
            ITy::Unit
            | ITy::Int
            | ITy::Bool
            | ITy::Char
            | ITy::Str
            | ITy::Never
            | ITy::Fixed(_)
            | ITy::Float(_)
            | ITy::Simd(..)
            | ITy::Mask(..)
            | ITy::Ptr(..)
            | ITy::RRef(..)
            | ITy::Gen(..)
            | ITy::Fn(..) => true,
            ITy::Borrow(m, ..) => !m.is_mut(),
            ITy::Array(_, t) => self.ity_is_copy(t),
            // An unsolved literal settles to a number, which is `copy`.
            ITy::Var(_) => self.infer.is_literal(ty) || self.infer.is_float_literal(ty),
            ITy::Param(p) => self.copy_tparams.contains(p),
            ITy::Named(n, _, args) => {
                let copy = (self.env.decls.struct_decl(n))
                    .map(|s| s.copy)
                    .or_else(|| self.env.decls.enum_decl(n).map(|e| e.copy))
                    .unwrap_or(false);
                copy && args.iter().all(|a| self.ity_is_copy(a))
            }
            _ => false,
        }
    }
}

/// Whether `e` binds tighter than any operator around it: a primary or postfix expression, which
/// a prefix (`&e`) or a suffix (`e.iter()`) leaves as it is.
fn tight(e: &ast::Expr) -> bool {
    use ast::ExprKind as K;
    matches!(
        e.kind,
        K::Name(_)
            | K::Path(_)
            | K::Call { .. }
            | K::MethodCall { .. }
            | K::Field(..)
            | K::Index { .. }
            | K::Str(_)
            | K::ByteStr(_)
            | K::Interp(_)
            | K::Tuple(_)
            | K::ArrayList(_)
            | K::ArrayRepeat { .. }
    )
}

/// The fix writing `before` ahead of `e` and `after` behind it, `e` in parentheses unless it is
/// `tight`.
pub(super) fn wrap(
    e: &ast::Expr,
    (before, after): (&str, &str),
    title: String,
    applicable: bool,
) -> EditFix {
    let start = Span {
        hi: e.span.lo,
        ..e.span
    };
    let end = Span {
        lo: e.span.hi,
        ..e.span
    };
    let (open, close) = match tight(e) {
        true => ("", ""),
        false => ("(", ")"),
    };
    let edits = [
        (start, format!("{before}{open}")),
        (end, format!("{close}{after}")),
    ];
    EditFix {
        title,
        applicable,
        edits: edits.into_iter().filter(|(_, t)| !t.is_empty()).collect(),
    }
}
