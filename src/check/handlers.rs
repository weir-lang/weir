//! Handler installation, clauses and continuations.

use super::calls::CallSlots;
use super::carrier::{ChargedBy, Extent, Held};
use super::edges::{By, Entrant};
use super::raw::lent_msg;
use super::view::QuietRead;
use super::withfacts::Precheck;
use super::*;
use withfacts::iface_fact;

/// What is known of the handler serving an op, which narrows what its result may borrow
/// (`Checker::declared_result`).
#[derive(Clone, Copy)]
pub(super) enum OpProvider<'a> {
    /// An instance whose `with` is in scope: what that `with` read of each op.
    Known(&'a BTreeMap<String, OpResult>),
    /// Any handler of the op's effect; of a trait effect, one whose clause row is the bound's.
    Any(Option<&'a BTreeSet<Atom>>),
    /// Handler `h`, whose Δ_inst has an op that may lend its instance (`lends`), or is empty.
    Handler {
        h: &'a HandlerDecl,
        lends: bool,
        has_inst: bool,
    },
}
/// R-SharedState: every plain write to state in `h`'s clauses and `finally` (closures in them
/// included), with the field whose place it writes (`None`: `self` whole): an assignment to or
/// `&mut` borrow of a place under `self`, a `match`'s (`match &mut p`, reported at `p`) among
/// them, or `push`/`pop` on a queue there.
pub fn plain_writes(h: &HandlerDecl) -> Vec<(Span, Option<String>)> {
    let written = |e: &Expr| -> Option<(Span, Option<String>)> {
        let (at, p) = match &e.kind {
            ExprKind::Assign(p, _) | ExprKind::Borrow(Mutability::Mut, p) => (e.span, &**p),
            ExprKind::Match {
                mode: MatchMode::Borrow(Mutability::Mut),
                scrutinee,
                ..
            }
            | ExprKind::VariantMatch {
                mutability: Mutability::Mut,
                scrutinee,
                ..
            }
            | ExprKind::ReflectMatch {
                mutability: Mutability::Mut,
                scrutinee,
                ..
            } => (scrutinee.span, &**scrutinee),
            ExprKind::Call { callee, args, .. }
                if matches!(
                    Builtin::from_name(callee),
                    Some(Builtin::Push | Builtin::Pop)
                ) =>
            {
                (e.span, args.first()?)
            }
            _ => return None,
        };
        self_rooted(p).then(|| (at, self_root_field(p).map(str::to_string)))
    };
    let mut out = Vec::new();
    for b in (h.clauses.iter().map(|c| &c.body)).chain(h.finally.as_ref()) {
        walk_block(b, &mut |e| {
            out.extend(written(e));
        });
    }
    out
}

/// Whether a borrow of type `&t` may point at a place of type `p` (`state_lends`): the same
/// type constructor (a struct or enum by name), raw storage, arrays and their views alike, any
/// type for a type parameter or answer type.
fn same_shape(t: &Ty, p: &Ty) -> bool {
    let raw = |t: &Ty| matches!(t, Ty::Ptr(..) | Ty::Slice(..) | Ty::Array(..));
    let any = |t: &Ty| matches!(t, Ty::Param(_) | Ty::Answer(_) | Ty::Error);
    match (t, p) {
        _ if any(t) || any(p) => true,
        (Ty::Named(a, ..), Ty::Named(b, ..)) => a == b,
        _ if raw(t) && raw(p) => true,
        _ => std::mem::discriminant(t) == std::mem::discriminant(p),
    }
}

/// The field of `self` a place rooted at `self` starts with (`self.f.g`, `*self.f` → `f`). A
/// pool node `*[pa] self.g` is region storage the handle names, not the field.
fn self_root_field(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Field(b, f) if matches!(&b.kind, ExprKind::Var(x) if x == "self") => Some(f),
        ExprKind::Deref(_, caps) if !caps.is_empty() => None,
        ExprKind::Field(b, _) | ExprKind::ReflectField(b, _) | ExprKind::Deref(b, _) => {
            self_root_field(b)
        }
        _ => None,
    }
}

/// The `self.f` a place under a field of `self` starts from (`self.f.g`, `*self.f` → `self.f`).
/// A pool node `*[pa] self.g` is region storage the handle names, not the field.
fn self_field_base(e: &Expr) -> Option<&Expr> {
    if self_field(e).is_some() {
        return Some(e);
    }
    match &e.kind {
        ExprKind::Deref(_, caps) if !caps.is_empty() => None,
        ExprKind::Field(b, _) | ExprKind::ReflectField(b, _) | ExprKind::Deref(b, _) => {
            self_field_base(b)
        }
        _ => None,
    }
}

/// The `self.f` whose bytes `bytes_storage(b)` makes storage when `b` is written `&mut` of a
/// place under it (`&mut self.buf`, `&mut *self.buf`): storage living as long as the instance,
/// the only kind its own region may have (R-Store, `own_storage_operand`).
fn storage_field(b: &Expr) -> Option<&Expr> {
    match &b.kind {
        ExprKind::Borrow(Mutability::Mut, p) => self_field_base(p),
        _ => None,
    }
}

/// A `bytes_storage` operand of a clause or `finally` of `h` (its id and span) that names bytes
/// living as long as the instance, with the borrow `&mut p` of a place `p` under a field of
/// `self` it is (`storage_field`): the operand itself (`&mut self.buf`, `&mut *self.buf`), or a
/// local `x` that the body binds only by `let x = &mut p` of such places and names only as such
/// operands (`let p = &mut self.buf; bytes_storage(p)`), so its value there is one of those
/// borrows, each taking the instance's loan of its place (`lend_storage`).
fn storage_operands(h: &HandlerDecl) -> Vec<(ExprId, Span, &Expr)> {
    let none: &[Param] = &[];
    let bodies = (h.clauses.iter())
        .map(|c| (&c.body, &c.params[..], c.cont.as_deref()))
        .chain(h.finally.as_ref().map(|b| (b, none, None)));
    let mut out = Vec::new();
    for (b, params, cont) in bodies {
        let mut operands: Vec<&Expr> = Vec::new();
        let mut lets: Vec<(&str, Span, &Expr)> = Vec::new();
        walk::walk_nodes(b, &mut |n| match n {
            walk::Node::Let(x, span, _, init) if storage_field(init).is_some() => {
                lets.push((x, span, init))
            }
            walk::Node::Expr(e) => {
                if let ExprKind::Call { callee, args, .. } = &e.kind
                    && Builtin::from_name(callee) == Some(Builtin::Raw(RawOp::BytesStorage))
                    && let Some(a) = args.first()
                {
                    operands.push(a);
                }
            }
            walk::Node::Let(..) => {}
        });
        let mut binders = Vec::new();
        walk::binders_in_block(b, &mut binders);
        let ids: HashSet<ExprId> = operands.iter().map(|a| a.id).collect();
        let resolves = |x: &str| {
            let bound_here = |&(y, s, ns): &walk::Binder<'_>| {
                y != x || ns != walk::Ns::Value || lets.iter().any(|l| l.0 == x && l.1 == s)
            };
            let elsewhere = |e: &Expr| !ids.contains(&e.id) && walk::names_of(e).contains(x);
            !params.iter().any(|p| p.name == x)
                && cont != Some(x)
                && binders.iter().all(bound_here)
                && !walk::any_expr(b, elsewhere)
        };
        for a in operands {
            if storage_field(a).is_some() {
                out.push((a.id, a.span, a));
            } else if let ExprKind::Var(x) = &a.kind
                && resolves(x)
            {
                let bound = lets.iter().filter(|l| l.0 == x);
                out.extend(bound.map(|&(_, _, init)| (a.id, a.span, init)));
            }
        }
    }
    out
}

/// The places `h`'s clauses and `finally` make storage of: each `p` of a `storage_operands`
/// borrow `&mut p`, with every such borrow lending it (its id, and its operand's span).
fn storage_lent(h: &HandlerDecl) -> Vec<(&Expr, Vec<(ExprId, Span)>)> {
    let mut lent: Vec<(&Expr, Vec<(ExprId, Span)>)> = Vec::new();
    for (_, span, borrow) in storage_operands(h) {
        let ExprKind::Borrow(_, p) = &borrow.kind else {
            continue;
        };
        let same = |q: &&Expr| print::expr(q) == print::expr(p);
        match lent.iter_mut().find(|(q, _)| same(q)) {
            Some((_, ops)) if ops.iter().any(|&(id, _)| id == borrow.id) => {}
            Some((_, ops)) => ops.push((borrow.id, span)),
            None => lent.push((p, vec![(borrow.id, span)])),
        }
    }
    lent
}

/// The first field `h` declares `mut`: its clauses and `finally` may write it (R-SharedState).
fn mut_field(h: &HandlerDecl) -> Option<&Param> {
    h.fields.iter().find(|f| f.mutable)
}

fn mut_field_note(h: &HandlerDecl, f: &Param) -> Note {
    Note {
        span: f.span,
        msg: format!(
            "`{}` declares `mut {}`: its clauses may write its state plainly",
            h.name, f.name
        ),
        surface: None,
    }
}

/// A `strict` handler's S edges migrate the task; only a suspending clause takes one.
fn strict_moves(h: &HandlerDecl) -> bool {
    h.attrs.policy == Policy::Strict && h.clauses.iter().any(|c| c.kind.suspends())
}

/// Whether `h` introduces a region of its own: a user allocator that serves no other's
/// (`region_from`). Each `with` of it binds the region fresh; its clauses' storage is it.
fn introduces_region(idx: &Index, h: &HandlerDecl) -> bool {
    idx.role(&h.effect).allocator() && h.attrs.region_from.is_none()
}

/// The Δ_inst capabilities of which a clause of the handler may leave a loan held at a
/// scheduling point (`CapInfo::loan_reach`), each with why. Clauses that reach none (`sched`
/// false; every allocator's, R-AllocNoSuspend) leave none: entering one that holds its loan
/// there is a scheduling point.
fn inst_loans(sched: bool, inst: &[CapInfo]) -> impl Iterator<Item = (usize, Fact)> + '_ {
    (inst.iter().filter(move |_| sched))
        .flat_map(|c| c.loan_reach.iter().map(|(&z, f)| (z, f.clone())))
}

/// Uses of the `held` parameters `held` other than as the argument of `task(f)`, or for a
/// `held(g)` one of `task_in(g, f)` with the clause's own `g` never assigned, each with whether
/// it is `held(g)` (R-Held clauses 1, 11). A plain one's use as a perform's argument is left to
/// `check_perform`, which admits only a forward (clause 1); a `held(g)` one is never forwarded.
fn held_misuses(b: &Block, held: &[(String, Option<String>)]) -> Vec<(Span, bool)> {
    if held.is_empty() {
        return Vec::new();
    }
    let group = |x: &str| held.iter().find(|(f, _)| f == x).map(|(_, g)| g.as_deref());
    let mut tasked = BTreeSet::new();
    let mut uses = Vec::new();
    walk_block(b, &mut |e| match &e.kind {
        ExprKind::Call { callee, args, .. }
            if Builtin::from_name(callee) == Some(Builtin::Task) =>
        {
            let plain = |a: &&Expr| matches!(&a.kind, ExprKind::Var(x) if group(x) == Some(None));
            tasked.extend(args.iter().filter(plain).map(|a| a.id));
        }
        ExprKind::Call { callee, args, .. }
            if Builtin::from_name(callee) == Some(Builtin::TaskIn) =>
        {
            if let [g, f] = &args[..]
                && let ExprKind::Var(x) = &f.kind
                && let Some(Some(own)) = group(x)
                && matches!(&g.kind, ExprKind::Var(y) if y == own)
            {
                tasked.insert(f.id);
            }
        }
        ExprKind::Perform { args, .. } => {
            let named = |a: &&Expr| matches!(&a.kind, ExprKind::Var(x) if group(x) == Some(None));
            tasked.extend(args.iter().filter(named).map(|a| a.id));
        }
        ExprKind::Call { callee, .. } if group(callee).is_some() => {
            uses.push((e.id, e.span, group(callee) != Some(None)));
        }
        ExprKind::Var(x) if group(x).is_some() => {
            uses.push((e.id, e.span, group(x) != Some(None)));
        }
        // The group parameter a task joins is the perform site's: never another.
        ExprKind::Assign(p, _)
            if matches!(&p.kind, ExprKind::Var(y)
                if held.iter().any(|(_, g)| g.as_deref() == Some(y))) =>
        {
            uses.push((e.id, e.span, true));
        }
        _ => {}
    });
    (uses.into_iter())
        .filter(|(id, ..)| !tasked.contains(id))
        .map(|(_, s, g)| (s, g))
        .collect()
}

/// The Δ_inst capabilities, by index in `h.caps`, that `h`'s clauses forward a plain `held`
/// argument to (R-Held clause 1): those a clause performs on with one of its `held` parameters
/// as an argument. Syntactic; `check_perform` judges each forward.
fn forward_targets(idx: &Index, h: &HandlerDecl) -> Vec<usize> {
    let mut out = Vec::new();
    for cl in &h.clauses {
        let Some(op) = idx.op(&h.effect, &cl.op) else {
            continue;
        };
        let held: Vec<&str> = (cl.params.iter().zip(&op.params))
            .filter(|(_, d)| d.held && d.group.is_none())
            .map(|(p, _)| p.name.as_str())
            .collect();
        if held.is_empty() {
            continue;
        }
        walk_block(&cl.body, &mut |e| {
            if let ExprKind::Perform { cap, args, .. } = &e.kind
                && args
                    .iter()
                    .any(|a| matches!(&a.kind, ExprKind::Var(x) if held.contains(&x.as_str())))
                && let Some(j) = h.caps.iter().position(|c| c.name == *cap)
                && !out.contains(&j)
            {
                out.push(j);
            }
        });
    }
    out
}

/// Uses of the clause's `Group` parameters `groups` other than as the group operand of
/// `slot_group_close` (R-Held clause 11). Syntactic, closures included.
fn group_param_misuses(b: &Block, groups: &[&str]) -> Vec<Span> {
    if groups.is_empty() {
        return Vec::new();
    }
    let mut closed = BTreeSet::new();
    let mut uses = Vec::new();
    walk_block(b, &mut |e| match &e.kind {
        ExprKind::Call { callee, args, .. }
            if Builtin::from_name(callee) == Some(Builtin::Slot(SlotOp::GroupClose)) =>
        {
            closed.extend(args.get(1).map(|a| a.id));
        }
        ExprKind::Var(x) | ExprKind::Discard(x) | ExprKind::Forget(x)
            if groups.contains(&x.as_str()) =>
        {
            uses.push((e.id, e.span));
        }
        _ => {}
    });
    (uses.into_iter())
        .filter(|(id, _)| !closed.contains(id))
        .map(|(_, s)| s)
        .collect()
}

/// Uses of `lent`, the block parameter of an `Alloc` `resize` clause, outside `unsafe` other
/// than as the block a `resize` perform forwards; `check_perform` rejects one of an effect
/// other than `Alloc` (R-UnsafeScope clause 3). Syntactic, closures included: every way the
/// clause could take the block out of `*lent`, a `replace` or a callee's, names `lent`.
fn lent_misuses(b: &Block, lent: &str) -> Vec<Span> {
    let mut ok = BTreeSet::new();
    let mut uses = Vec::new();
    walk_block(b, &mut |e| match &e.kind {
        ExprKind::Unsafe(u) => walk_block(u, &mut |x| {
            ok.insert(x.id);
        }),
        ExprKind::Perform { op, args, .. } if op == RESIZE_OP => {
            ok.extend(args.first().map(|a| a.id));
        }
        ExprKind::Var(x) | ExprKind::Discard(x) | ExprKind::Forget(x) if x == lent => {
            uses.push((e.id, e.span));
        }
        _ => {}
    });
    (uses.into_iter())
        .filter(|(id, _)| !ok.contains(id))
        .map(|(_, s)| s)
        .collect()
}

/// The capabilities, of Δ_inst and its own, that `h`'s `finally` names (`WithFacts::fin_caps`):
/// those it takes from outside it (`free_names`), not a `with` binder of its own spelled alike.
fn finally_caps(h: &HandlerDecl) -> BTreeSet<String> {
    let Some(fb) = &h.finally else {
        return BTreeSet::new();
    };
    let named = free_names([], fb);
    let caps = (h.caps.iter().map(|c| &c.name)).chain(h.finally_cap.as_ref());
    caps.filter(|c| named.contains(c.as_str()))
        .cloned()
        .collect()
}

/// Whether a clause of kind `k` returns its value to the `with`, whose value it becomes, rather
/// than to its perform site (`tail`, `fallible`) or nowhere (`terminal`).
fn returns_to_with(k: Kind) -> bool {
    matches!(k, Kind::Raise | Kind::Linear | Kind::Once)
}

/// The first `cancel` of a clause of `h` outside its tail position, when `h` has no frame
/// capability its nested clause frames could come from (R-FrameAlloc clause 8). Syntactic.
fn cancel_nests(idx: &Index, h: &HandlerDecl) -> Option<Span> {
    if idx.frame_cap(&h.caps).is_some() {
        return None;
    }
    (h.clauses.iter()).find_map(|cl| non_tail_cancels(&cl.body).first().copied())
}

/// Where `h` may cancel a continuation it holds, if its code also has a `resume` that could
/// answer for the cancelled body: its first `cancel`, or its first `slot_submit` in a `once`
/// clause, whose op the device may end by `-ECANCELED` (R-Device clause 7). A clause's
/// `resume` answers for one where `answers_with_resume` says so, or, in tail position too, where
/// `h` holds a `table`: the `with` may drive a body a device cancelled. Syntactic.
pub(super) fn resumes_cancelled(h: &HandlerDecl, table: bool) -> Option<Span> {
    let submits = |e: &Expr| {
        matches!(&e.kind, ExprKind::Call { callee, .. }
            if Builtin::from_name(callee) == Some(Builtin::SlotSubmit))
    };
    let answers = (h.clauses.iter()).any(|c| match table {
        true => writes_resume(&c.body),
        false => answers_with_resume(c),
    });
    if !answers && !h.finally.as_ref().is_some_and(writes_resume) {
        return None;
    }
    let mut code = (h.clauses.iter().map(|c| (&c.body, c.kind == Kind::Once)))
        .chain(h.finally.iter().map(|b| (b, false)));
    let at = code.find_map(|(b, once)| {
        find_expr(b, |e| {
            matches!(e.kind, ExprKind::Cancel(_)) || once && submits(e)
        })
    });
    at.map(|e| e.span)
}

/// Whether a clause of `h` runs code of its own after a `resume` or `cancel` returns, at the
/// end of the body it drove: one outside its tail position (R-Escape clause 9). Syntactic.
fn runs_at_exit(h: &HandlerDecl) -> bool {
    (h.clauses.iter()).any(|cl| drives_outside_tail(&cl.body))
}

/// R-SharedState, by `h`'s declaration at the instantiation `sub` (none: its own body's): its
/// clauses and `finally` may write the state when it declares a `mut` field, a field holding a
/// handle into a region (every copy of the handle reaches the same storage, which a clause may
/// write through a copy or a callee no syntax shows, R-Spawn clause 12), or a field that holds
/// a region owner outside a `Mutex`, as instantiated, whose allocator state an allocation
/// through it writes (`holds_owner`, R-Owner clause 12). An `unsafe portable` struct's own
/// storage is no handle: its assertion stands for its fields (U3, `Index::state_handles`).
pub(super) fn declared_writes_state(idx: &Index, h: &HandlerDecl, sub: &[(String, Ty)]) -> bool {
    mut_field(h).is_some()
        || (h.fields.iter())
            .any(|f| idx.state_handles(&f.ty) || idx.holds_owner(&f.ty.subst_ty(sub)))
}

/// What a handler's own declaration decides for its clauses and `finally`, read once per
/// handler: no inference round or body pass changes it.
pub(super) struct HandlerStatic {
    cancel_nests: Option<Span>,
    fin_caps: BTreeSet<String>,
    fin_fields: BTreeSet<String>,
    /// The `self` fields the clauses name, which `finally` may re-enter through them.
    reentry: BTreeSet<String>,
    /// Why another thread may not read the state while a clause runs (`state_unshared`).
    unshared: Rc<[Reason]>,
}

/// What every clause and `finally` of one check of a handler's body shares: its Δ_inst, and
/// what `ClauseCtx` takes from it and from the pass's region binders.
struct Clauses<'a> {
    inst_caps: &'a [(&'a str, &'a CapInfo)],
    fields: Rc<[Param]>,
    par_denied: Rc<[(Reason, Fact)]>,
    stat: &'a HandlerStatic,
}

impl Clauses<'_> {
    /// The context of `h`'s `finally`, whose `with` has type `with_ty`: what every piece of
    /// its handler-local code shares, which a clause's context extends (`check_clause`).
    fn finally_ctx(&self, h: &HandlerDecl, with_ty: &Ty) -> ClauseCtx {
        ClauseCtx {
            recv: h.attrs.recv,
            // `finally` holds no receiver loan: no S edge counts as outer (R-Loan).
            base: BELOW_OUTER,
            kind: Kind::Tail,
            with_ty: with_ty.clone(),
            fields: self.fields.clone(),
            allocator: false,
            held: Vec::new(),
            limits: Rc::default(),
            lent: None,
            cross: h.attrs.dispatch == Dispatch::Cross,
            finally: true,
            strict: h.attrs.policy == Policy::Strict,
            par_denied: self.par_denied.clone(),
            unshared: self.stat.unshared.clone(),
            op_ret: None,
            clause_param_refs: BTreeMap::new(),
            contents_read: None,
            own_storage: None,
            storage_operands: Rc::default(),
            fixed_row: None,
            frame_cap: None,
        }
    }
}

/// Whether `clause_with_ty`'s probe of clause `cl` cannot fix the answer type, read from its
/// syntax: its kind returns no value to the `with` (a `fallible` clause only its `abort`
/// value), and nothing in it, closures included, is typed by the answer type: no `resume`'s
/// value, `abort` value or task result (`task`, `task_in`).
fn fixes_no_answer(cl: &Clause) -> bool {
    let typed = |e: &Expr| match &e.kind {
        ExprKind::Resume(..) | ExprKind::Abort(_) => true,
        ExprKind::Call { callee, .. } => matches!(
            Builtin::from_name(callee),
            Some(Builtin::Task | Builtin::TaskIn)
        ),
        _ => false,
    };
    matches!(cl.kind, Kind::Tail | Kind::Terminal | Kind::Fallible)
        && !walk::any_expr(&cl.body, typed)
}

/// The checker state before a silent clause check that a repeat may change again
/// (`Checker::quiet_mark`).
struct QuietMark<'p> {
    uid: usize,
    /// `Checker::quiet_sizes`.
    sizes: [usize; 5],
    /// In a debug build, the log of reads of a check around this one (`Checker::quiet_reads`).
    #[cfg_attr(not(debug_assertions), allow(dead_code))]
    outer: Option<Vec<QuietRead<'p>>>,
}

/// `clause_with_ty`'s silent check of a clause that `clause_precheck`'s check makes redundant
/// (`fixes_no_answer`, `Checker::repeat_since`): the capability uids it would hand out, and in
/// a debug build what the precheck's check read.
struct Repeat<'p> {
    uids: usize,
    #[cfg_attr(not(debug_assertions), allow(dead_code))]
    reads: Vec<QuietRead<'p>>,
}

/// What checking a handler's `finally` tells (`Checker::check_finally`).
struct FinallyCheck {
    /// Its effect, without edges to its own instance.
    eff: Eff,
    /// What the values it resumes continuations with may borrow.
    resumed_with: OpResult,
    /// The regions whose storage it writes.
    puts: BTreeSet<Storage>,
    /// The edges R-Edge admits at every `resume` (R-Envelope); `None` if it resumes none.
    resumed: Option<Edges>,
    /// What it did with the nodes its `with` names (`StateMarks`).
    state: StateMarks,
    /// The type parameters a value it destroys may hold (R-TypeBound clause 9).
    destroys: BTreeSet<String>,
    /// The regions it writes values of each type parameter into as raw storage.
    stores: BTreeMap<String, BTreeSet<String>>,
    /// What its destroyers' pools hold of the handler's capabilities (`Ctx::destroy_pools`).
    pools: BTreeMap<String, BTreeSet<String>>,
    /// Whether it may store in what one field brings a borrow of what the fields bring.
    within: bool,
}

/// What checking every clause of a handler tells (`Checker::check_clauses`).
struct ClausesCheck {
    /// Their joined effect: ω_esc before it is cut to outer capabilities.
    esc: Eff,
    /// The part of `esc` each `with` takes at its own site: every clause's but the A edges of
    /// one that runs on its perform site and resumes no body, which each perform of its op
    /// takes instead (`CapInfo::escapes`, R-Conform clause 3).
    at_with: Eff,
    /// What the values of non-tail clauses and the `abort` values of `fallible` ones, which
    /// become the `with`'s, may borrow.
    returned: OpResult,
    /// The edges R-Edge admits at every `resume` (R-Envelope); `None` if none resumes.
    resumed: Option<Edges>,
    /// What they did with the nodes the `with` names (`StateMarks`).
    state: StateMarks,
    /// The type parameters a value they destroy may hold (the summary's `destroys`, which
    /// R-Canon clause 11 reads).
    destroys: BTreeSet<String>,
    /// The ops whose clauses may store within a parameter, with it (the summary's `within`).
    within: BTreeSet<Option<(String, usize)>>,
    /// The regions they write values of each type parameter into as raw storage (the
    /// summary's `stores`, which R-Canon clause 11 reads).
    stores: BTreeMap<String, BTreeSet<String>>,
    /// What their destroyers' pools hold of the handler's capabilities (the summary's
    /// `destroy_pools`, which R-Canon clause 11 reads).
    pools: BTreeMap<String, BTreeSet<String>>,
}

/// What a `with` runs wherever it is left: its handler's `finally` (its outer effect, the
/// Δ_inst instances it names, held at the body's migration points, and the region storage
/// written at every exit, R-Spawn), then the release of what the dropped state holds: each
/// field that holds an owner, with the origins its constructor argument brought.
struct FinallyRun<'a> {
    handler: &'a str,
    eff: &'a Eff,
    inst_used: &'a [usize],
    puts: &'a BTreeSet<Storage>,
    state: &'a [(Ty, BTreeSet<usize>)],
    /// What each exit's code enters (`run_point`): `eff`'s, the backings the owners in the state
    /// brought that `finally` uses, and, when a clause's code runs there, what a perform of its
    /// ops enters past the own instance (`CapInfo::reach`, `CapInfo::backs`).
    entry: &'a Eff,
    /// The instance node, when code of its runs at the exit (`finally`, a clause's code after
    /// its `resume`, its fields' glue): it writes through the `&mut`s the state holds.
    writer: Option<usize>,
    /// The instance node, when code of its runs where a path leaves the `with` before the body's
    /// end (`reads_at_exit`): it reads what the fields borrow.
    reader: Option<usize>,
}

/// What ends with a `with` at `span`, named `what`: its instance
/// and state nodes, and the region a user allocator introduced (R-Escape).
struct WithEnd<'a> {
    what: &'a str,
    gone: [usize; 2],
    span: Span,
    /// The handler is `strict` and the body suspends on it: what leaves the body may come from
    /// another thread (R-Migrate clause 4).
    moved: bool,
}

impl<'p> Checker<'p> {
    /// Consumes continuation `k`, which this code must own (R-ContCapture); returns its type,
    /// `None` after a reported error.
    pub(super) fn consume_cont(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        k: &str,
        span: Span,
    ) -> Option<(Ty, Kind)> {
        let (id, ty) = self.owned_value(ctx, flow, k, span)?;
        self.consume_local(ctx, flow, id);
        match ty {
            Ty::Cont(t, kind) => {
                self.own_check(ctx, flow.owner(id), &format!("continuation `{k}`"), span);
                Some((*t, kind))
            }
            Ty::Error => None,
            ty => {
                self.err(
                    Rule::Type,
                    span,
                    format!("`{k}: {ty}` is not a continuation"),
                );
                None
            }
        }
    }

    /// R-ContCapture (owners): `resume`, `cancel`, `push` and the table built-ins take a value
    /// this code owns: its own continuation, or one taken from its state or a fresh queue. Code
    /// outside a clause or `finally` (a function, a closure, drop glue) owns none.
    pub(super) fn own_check(&mut self, ctx: &Ctx, o: Owner, what: &str, span: Span) {
        if !ctx.resume_site || o == Owner::Foreign {
            let msg = format!(
                "{what} is not this code's: only a clause or `finally` owns its handler's continuations, and not what crossed an op, call or `with` boundary or is reached through a borrow"
            );
            self.err(Rule::ContCapture, span, msg);
        }
    }

    /// `resume` or `cancel` (`what.0`) drives the body of the continuation it consumed on this
    /// frame, lent the clause's hold in the receiver's mode (R-Loan clause 5), as one point: the
    /// body enters Δ_inst, runs until its next suspension or its end (its frames are then gone,
    /// the fields' facts forgotten). The body, a parked body or a `held` task, is code this point
    /// runs and cannot see, which no type says reaches no scheduling point (`Unseen::Opaque`,
    /// R-Unseen, decision 2201); then `at`, the body's edges as this code takes them (`what.1`
    /// naming them), apply on that state, abort paths included (R-OnAbort clause 7; decisions
    /// 767, 833). In `finally` the body may enter the own instance (R-Loan clause 6), so `at`
    /// enters it. Returns the loans only the caller can check and the scheduling point, which
    /// the code running this code inherits through the effect it returns: the `with` whose exit
    /// runs this `finally`, or the perform of a non-suspending op (decision 2181). A suspending
    /// clause's perform is a scheduling point already, by its own S edge, so it returns none:
    /// its clause's `sched` is the instance's (`CapSig::sched`), which its other ops' performs
    /// read (decision 771).
    pub(super) fn drive(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        at: &Eff,
        span: Span,
        (lend, what): (&str, &str),
    ) -> Eff {
        ctx.children_beside(flow);
        if let Some(f) = ctx.frame {
            flow.set(f, false);
        }
        self.forget_unknown_writes(ctx, flow);
        self.own_entry(ctx, flow, &[], Entrant::Body, span, lend);
        let enters = ctx
            .scope_caps()
            .filter(|(_, c)| c.state.is_some_and(|s| ctx.inst_states.contains(&s)))
            .map(|(_, c)| c.uid)
            .collect();
        let mut entry = Eff {
            enters,
            ..Eff::default()
        };
        Unseen::Opaque.run(&mut entry);
        let mut at = at.clone();
        at.enters.extend(ctx.own_cap);
        Unseen::Opaque.run(&mut at);
        let mut out = Eff {
            loans: self.run_point(ctx, flow, (&at, Use::entering(&entry)), span, what),
            ..Eff::default()
        };
        if (ctx.clause.as_ref()).is_none_or(|c| !c.kind.suspends()) {
            Unseen::Opaque.run(&mut out);
        }
        // A clause run this non-tail drive's loop makes, above it, is a chunk of the handler's
        // frame capability, taken back where that run returns (R-FrameAlloc clauses 6, 8), after
        // any move of the task the driven body makes (R-Migrate clause 2). Only a body that
        // suspends on the handler again makes one, which each `with` knows (`holds_frames`).
        if at.migrates()
            && self.at.is_some_and(|a| self.idx.nesting_drive_at(a))
            && let Some(u) = (ctx.clause.as_ref())
                .filter(|c| !c.finally)
                .and_then(|c| c.frame_cap)
            && let Some((n, c)) = ctx.scoped_caps().find(|(_, c)| c.uid == u)
            && !self.defer_frame_hold(c, &at.strict_why(), true)
        {
            let doing = format!(
                "{what} may move the task to another thread while a clause run above this one, a frame chunk of `{n}`, has not taken it back"
            );
            self.frame_hold_check(ctx, flow, c, &at.strict_why(), (span, &doing));
        }
        out
    }

    /// R-ContCapture: a value that becomes the `with`'s outlives the state that owns
    /// this code's continuations.
    pub(super) fn owned_out(&mut self, ty: &Ty, owner: Owner, what: &str, span: Span) {
        if matches!(owner, Owner::Own | Owner::OwnCont) && self.owns_cont(ty) {
            self.err(
                Rule::ContCapture,
                span,
                format!("{what} outlives the handler's state, and it holds a continuation of it"),
            );
        }
    }

    pub(super) fn check_resume(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        k: &str,
        v: &Expr,
        span: Span,
    ) -> ExprInfo {
        let ExprInfo {
            ty: vt,
            mut eff,
            origins,
            ..
        } = self.check_expr(ctx, flow, v);
        self.result_loans(ctx, flow, (&vt, &origins), "the `resume`", v.span);
        // The value becomes the result of the op that captured `k`, in a body that may outlive
        // this code (R-HandOut). It borrows the perform site's frame only for the clause's own
        // continuation, which runs on that frame: a copy of it is the same continuation.
        let own = ctx.resume_site
            && matches!(ctx.lookup(k), Some(Binding::Local(id)) if flow.owner(*id) == Owner::OwnCont);
        if ctx.resume_site {
            // R-HandOut clause 8, as for a clause's value.
            let kept = (ctx.clause.as_ref()).is_none_or(|c| {
                self.state_lends_written(&c.fields, &vt)
                    && !self.lends_unwritten_only(ctx, flow, &c.fields, &origins)
            });
            let allow = OpResult {
                args: false,
                state: !kept,
                deps: true,
                frame: own,
                inst: true,
            };
            let what = "the `resume` value, which the resumed body holds as its op result,";
            let none = BTreeSet::new();
            let handed = (&vt, &origins, &none);
            let (got, _) = self.handed_value(ctx, flow, handed, (allow, kept), what, v.span);
            if let Some(h) = self.handed.last_mut() {
                let to = if own { &mut h.own } else { &mut h.other };
                to.join(got);
            }
        }
        // Under a `strict` handler the continuation may run on another thread than this code:
        // the value it is handed crosses to it (R-Migrate clause 4).
        if ctx.clause.as_ref().is_some_and(|c| c.strict) {
            let what = ("the `resume` value", "this `strict` handler");
            self.crossing_check(ctx, flow, (&vt, &origins), what, v.span);
        }
        // The resumed body runs here, and may allocate through or release an owner the value
        // is, holds or borrows: its backing is entered here, as a callback's argument's is
        // (R-Owner clause 9; decision 731).
        if self.idx.may_carry(&vt) {
            let at = (self.at.map(Point::At), v.span);
            let how = "the resumed body's use of the `resume` value";
            eff.join(self.enter_backings(ctx, flow, &origins, at, (Role::Alloc, Some(&vt)), how));
        }
        let cont = self.consume_cont(ctx, flow, k, span);
        // The op's declared origins bind every continuation it may resume (decision 202): only
        // the clause's own continuation may borrow its parameters and the frame behind them.
        if ctx.resume_site
            && let Some((want, _)) = &cont
        {
            let no_params = BTreeMap::new();
            let (params, frame) = match &ctx.clause {
                Some(cl) if own => (&cl.clause_param_refs, ctx.frame),
                _ => (&no_params, None),
            };
            self.check_declared_ret_origins(
                ctx,
                flow,
                want,
                params,
                frame.into_iter().chain(ctx.instance_nodes(flow)),
                &origins,
                v.span,
                "the `resume` value",
                Rule::HandOut,
            );
        }
        // `resume` hands the receiver loan to the body, so its S edges do not cross it here:
        // they are the body's, which holds the lent state, so R-Loan does not apply to them
        // here; it may abort to an outer handler through this frame, suspend with it, resume
        // more than once, or migrate the task with it (R-Edge, R-Migrate).
        let at = Eff {
            susp: VecSet::new(),
            ..ctx.resume_eff.clone()
        };
        let lend = ("`resume`", "the resumed continuation");
        eff.join(self.drive(ctx, flow, &at, span, lend));
        // The resumed body's callback calls run here, on the state the body left (R-Envelope).
        let aborts = ctx.resumed.is_none_or(|e| e.a);
        let admitted = Edges {
            s: true,
            ..self.callback_edges(ctx, flow, (aborts, TrialAbort::Resumed), span)
        };
        ctx.resumed = Some(ctx.resumed.map_or(admitted, |e| e.intersect(admitted)));
        // The value is the captured op's result, whichever clause captured `k`.
        if let Some((want, _)) = &cont {
            self.expect_ty(want, &vt, v.span);
        }
        let ty = match &ctx.clause {
            Some(cl) if ctx.resume_ty.is_none() => cl.with_ty.clone(),
            _ => ctx.resume_ty.clone().unwrap_or(Ty::Unit),
        };
        let mut taken = ctx.resume_eff.edges_to(|_| true);
        if ctx.resume_eff.diverge {
            taken.may_diverge(ctx.resume_eff.diverge_why());
        }
        eff.join(taken);
        // The value is the answer, the `with` body's or another clause's, not the argument: it
        // borrows storage outside the `with` (`Ctx::answer`).
        ExprInfo::new(ty, eff).with_origins(ctx.answer.into_iter().collect())
    }

    /// R-HandOut for a value a clause or `finally` hands out of itself, which outlives it: its
    /// value (the op result, or the `with`'s), a `resume` value (the body's op result) or an
    /// `abort` value (the `with`'s). It may reach, by its origins and the binders of the regions
    /// its type names (R-Escape), only what outlives this code and what a `resume` value borrows
    /// (`Ctx::answer`, which outlives the state and the body's frames), and the handler's state
    /// and the perform site's frame where `allow` says so (`left_behind`); `kept` when R-HandOut
    /// clause 8 is what cleared `allow.state`, which a refused borrow of the state then cites.
    /// Returns what it borrows of those, and whether it names a region it may not. Nor, by
    /// R-ShapeStable, into an enum payload or through a non-unique path (`shape_exit`).
    pub(super) fn handed_value(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        (ty, origins, tied): (&Ty, &BTreeSet<usize>, &BTreeSet<usize>),
        (allow, kept): (OpResult, bool),
        what: &str,
        span: Span,
    ) -> (OpResult, bool) {
        let mut named = Vec::new();
        ty.held_regions(&mut named);
        let binders: BTreeSet<usize> = (named.iter())
            .filter_map(|r| ctx.region_binder(r))
            .collect();
        let mut from = origins | &binders;
        for r in &named {
            ctx.region_gains(flow, r, &mut from);
        }
        let reached = flow.reach(&from);
        let shaped = reached.difference(tied).copied().collect();
        self.shape_exit(ctx, (ty, Leaving::Value), &shaped, what, span);
        let nodes = (binders.iter().chain(&reached).copied()).filter(|&x| Some(x) != ctx.answer);
        let bad = ctx.left_behind(flow, nodes, allow);
        if let Some(x) = bad {
            let l = &ctx.locals[x];
            let it = match l.region.as_ref().filter(|_| binders.contains(&x)) {
                Some(r) => format!("names region `{r}`, which `{}` owns", l.label()),
                None => format!("borrows {}", ctx.storage_label(x)),
            };
            let mut msg = format!("{what} outlives this code, and it {it}, which ends first");
            if kept && Some(x) == ctx.self_state {
                msg.push_str(": no borrow of state a clause may write leaves its clause (R-HandOut clause 8); hand out a copy, or lend inward by taking a callback `f: fn(&T) -> R within names only {}` and returning `f(&self.x)`");
            }
            self.err(Rule::HandOut, span, msg);
        }
        (
            ctx.borrowed_of(&reached),
            bad.is_some_and(|x| binders.contains(&x)),
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_with(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        cap: &str,
        (handler, handler_span): (&str, Span),
        targs: &[(Ty, Span)],
        caps: &[CapArg],
        args: &[Expr],
        body: &Block,
        span: Span,
        exp: Option<&Ty>,
    ) -> ExprInfo {
        // Every early exit follows a reported error.
        let none = || ExprInfo::of(Ty::Error);
        let with_id = self.at;
        let Some(h) = self.idx.handler(handler) else {
            self.err(
                Rule::Name,
                handler_span,
                format!("unknown handler `{handler}`"),
            );
            return none();
        };
        let Some(effect) = self.idx.effect_decl(h.effect.as_str()) else {
            return none();
        };
        // R-Canon clause 10: a canonical handler's clauses were checked with its trait
        // capabilities as canonical installations, which only a canonical installation supplies.
        if self.idx.nested_trait_caps(h).contains(&true) {
            let msg = format!(
                "`{handler}` is canonical and takes trait capabilities, which its clauses take as canonical installations: install it with `canon {}<…>`",
                h.effect
            );
            self.err(Rule::Canon, handler_span, msg);
            return none();
        }
        // R-NoReentry: Δ_inst is the context at installation, which lacks the new capability.
        let names_cap = |c: &CapArg| matches!(&c.kind, CapArgKind::Name(x) if x == cap);
        if caps.iter().any(names_cap) && ctx.lookup(cap).is_none() {
            self.err(
                Rule::NoReentry,
                span,
                format!("`{handler}` is given `{cap}`, the capability it is creating, which it cannot be given"),
            );
            return none();
        }
        let Some(inst) = self.resolve_caps(ctx, flow, caps) else {
            return none();
        };
        let what = format!("handler `{handler}`");
        let inst_caps: Vec<(&str, &CapInfo)> = (h.caps.iter().map(|p| p.name.as_str()))
            .zip(&inst)
            .collect();
        // An undeclared `drops` bound constrains only what its clauses and `finally` destroy,
        // as a function's does (R-TypeBound clause 9); a trait bound has no state and destroys
        // none. The clauses are checked once, under the bounds of Δ_inst (R-Bound); what a
        // `with` learns of them is their summary, instantiated with what it supplies
        // (`WithFacts`). What its clauses and `finally` destroy of its type parameters is what
        // this code instantiates them with: the glue they may run is in its clause row
        // (R-NoAmbient).
        let hid = self.handler_instance(h);
        let iface = self.handler_summary(h);
        let no_destroys = BTreeSet::new();
        let destroyed = match self.idx.is_canon_bound(handler) {
            true => &no_destroys,
            false => &iface.destroys,
        };
        let (tps, destroys) = ((&h.tparams[..], targs), (destroyed, &iface.destroys));
        let (_, sub, mut instances, ok) =
            self.instantiate(ctx, &what, tps, (&h.caps, &inst), destroys, span);
        let pool_glue = std::mem::take(ctx.pool_glue.get_mut());
        if !ok {
            return none();
        }
        if !self.idx.is_canon_bound(handler) {
            let at: Vec<Ty> = targs.iter().map(|(t, _)| t.clone()).collect();
            self.lent_in_result(h, &at, span);
        }
        // R-FrameAlloc clauses 6 and 8: the frames the handler's clauses nest are chunks of its
        // first Δ_inst `Alloc`, taken where no A edge is charged.
        let frames = self.idx.handler_frames(h).taken();
        if let Some(j) = frames {
            let what = format!("a nested clause frame of `{handler}`");
            self.frame_alloc_tail(&inst[j], caps[j].span, &what);
        }
        if self.probe.is_some() {
            self.probe_handler(h, hid, &iface, span);
        }
        let hi = iface.handler.as_ref().expect("a handler's summary");
        let facts = std::sync::Arc::clone(&hi.facts);
        self.supply_check(
            Some((ctx, flow)),
            (&what, &h.caps, true, None),
            (caps, (&[], &[]), &BTreeSet::new()),
            &inst,
            &iface,
            span,
        );
        // The capabilities fix each slot as a call's do (R-Home clause 4, `fix_call_slots`).
        let mut inst_reg = super::calls::RegionInst::default();
        let tparam = |slot: &str| {
            slot == AMBIENT
                || (h.tparams.iter())
                    .any(|tp| tp.bound.sort == ParamSort::Region && tp.name == slot)
        };
        let ambient = |a: &str| format!("the instance's region `_` to `{a}`");
        let words = (handler, &ambient as &dyn Fn(&str) -> String);
        let (at, caps_got) = (
            (&mut inst_reg, CallSlots::Signature),
            (&h.caps[..], &inst[..]),
        );
        let none = (std::iter::empty(), &[][..]);
        self.fix_call_slots(at, caps_got, none, (&tparam, words), span);
        // A region owner field owns the instance's `_` (R-Home clause 15), as an owner field owns
        // a struct's home: an owner local brings its region, a new owner a fresh one, which the
        // instance binds and a capability may not fix.
        let owner_arg = (h.fields.iter().zip(args))
            .find(|(p, _)| matches!(p.ty, Ty::Owner(..)))
            .map(|(_, a)| a);
        let state_region = owner_arg
            .filter(|_| !self.idx.role(&h.effect).allocator())
            .map(|a| match self.owner_named(ctx, a) {
                Some(r) => RegionId::named(&r),
                None => self.fresh_region(ctx, cap),
            });
        if let Some(r) = &state_region {
            if let Some(fixed) = inst_reg.get(AMBIENT) {
                let msg = format!(
                    "`{handler}`'s region owner field owns the instance's region `_`, but a capability fixes it to `{fixed}`"
                );
                self.err(Rule::Home, span, msg);
            }
            let what = || "the instance's owner field".to_string();
            inst_reg.fix(AMBIENT, r.name(), &what, true);
        }
        let fpts: Vec<Ty> = h.fields.iter().map(|p| p.ty.subst_ty(&sub)).collect();
        let nodes: Vec<usize> = inst.iter().filter_map(|c| c.node).collect();
        let saved_home = std::mem::replace(
            &mut self.moving_home,
            state_region.as_ref().map(|r| r.name().to_string()),
        );
        // A field is expected in the caller's terms: the slots the capabilities and the owner
        // field fixed, and a region parameter nothing fixed yet the installer's ambient region
        // (R-Home clauses 6, 14).
        let pairs = inst_reg.pairs();
        let rparams: Vec<String> = (h.tparams.iter())
            .filter(|tp| tp.bound.sort == ParamSort::Region)
            .map(|tp| tp.name.clone())
            .collect();
        let seed = super::calls::Seed {
            signature: true,
            pairs: &pairs,
            rparams: &rparams,
            wanted: &[],
            settle: false,
            ensures: false,
            perform: None,
            apart: &[],
            lockless: false,
        };
        let footed = (&fpts[..], &[][..], &[][..]);
        let types = (ArgTypes::Deferred, seed);
        // An argument for a field of type `Group` may be one (R-Held clause 11).
        let groups = (h.fields.iter().zip(args)).filter(|(p, _)| p.ty == Ty::Group);
        self.group_spots.extend(groups.map(|(_, a)| a.id));
        let mut ctor_args =
            self.check_args_footed(ctx, flow, footed, types, args, span, &what, &nodes);
        if h.foreign.is_none() {
            let of_its_own = iface.within.contains(&None);
            let from = |i| (0..args.len()).filter(|&j| j != i || of_its_own).collect();
            ctor_args.gains = (0..args.len()).map(|i| (i, from(i))).collect();
        }
        // Its clauses may store what the fields borrow at a Δ_inst capability's holder
        // positions.
        self.cross_args(ctx, flow, &ctor_args, &inst, span);
        let handed = (&ctor_args.tys[..], &ctor_args.origins[..]);
        self.clauses_store(ctx, flow, handed, &inst, span);
        self.forget_ran(ctx, flow, &nodes);
        self.moving_home = saved_home;
        // The fields fix the slots the capabilities left as a call's arguments do (R-Home
        // clause 4), one naming another region reported there.
        let (at, no_caps) = ((&mut inst_reg, CallSlots::Signature), (&[][..], &[][..]));
        let fields = (h.fields.iter().map(|p| &p.ty), &ctor_args.tys[..]);
        let named = |slot: &str| slot == AMBIENT || h.tparams.iter().any(|tp| tp.name == slot);
        self.fix_call_slots(at, no_caps, fields, (&named, words), span);
        for ((p, t), a) in h.fields.iter().zip(&ctor_args.tys).zip(args) {
            if !inst_reg.unfailed(&p.ty) {
                continue;
            }
            let inst_ft = p.ty.map_regions(&inst_reg.sig_renamed()).subst_ty(&sub);
            // A new owner moved into the owner field opens the instance's region. A branded owner
            // moved into an allocator's owner field (or a `T` field) forgets its brand: by value,
            // an unbranded owner type admits a branded one (W-Type clause 7).
            let t = &*super::opened(&inst_ft, t);
            self.expect_ty(&inst_ft, t, a.span);
        }
        let at = (&inst_reg, inst_reg.sig_renamed());
        self.cap_instance_check((&h.caps, &inst), &sub, at, span, &what);
        // A region parameter nothing fixed is the installer's ambient region (R-Home clause 8),
        // whatever this code calls a region of its own.
        let installer_amb = self.scope.root.unwrap_or(AMBIENT);
        let mut inst_reg = inst_reg.into_regions();
        let unfixed: Vec<String> = (rparams.into_iter())
            .filter(|r| !inst_reg.contains_key(r))
            .collect();
        inst_reg.extend(
            unfixed
                .iter()
                .map(|r| (r.clone(), installer_amb.to_string())),
        );
        let ctor = ctor_args.eff.clone();
        // The constructor arguments may have ended what a capability argument depends on.
        self.recheck_caps(ctx, flow, caps, &inst);
        // The handler's state does not exist yet, so nothing in it is its own (R-ContCapture).
        for (((p, ft), a), &o) in h.fields.iter().zip(&fpts).zip(args).zip(&ctor_args.owners) {
            if self.owns_cont(ft) && o != Owner::Fresh {
                self.err(
                    Rule::ContCapture,
                    a.span,
                    format!(
                        "handler field `{}` may hold a continuation, so it starts empty: the instance's state, which would own one, does not exist yet",
                        p.name
                    ),
                );
            }
        }
        // A user allocator introduces a region of its own, with an identity like any binder's.
        let own_region = introduces_region(&self.idx, h).then(|| self.fresh_region(ctx, cap));
        // The field types, instantiated, are the installer's: their portability is judged here.
        let fields_portable = fpts.iter().all(|t| self.portable(t));
        // The signature its capability has here, read in the handler's context (its `_` is not
        // `main`'s `heap` or an initialiser's `ct`); the body instance reports its clauses' kinds.
        let handler_scope = UnitScope {
            rparam_ids: inst_reg,
            ..UnitScope::default()
        };
        let saved = std::mem::replace(&mut self.scope, handler_scope);
        self.mute += 1;
        let mut sig = self.handler_sig(h, effect, &sub, &inst, own_region.as_ref(), hi.resume);
        sig.portable_state &= fields_portable;
        // What its clauses and `finally` destroy runs with no capability: in its clause row and
        // this code's, as a call's.
        (sig.row).extend(instances.ambient.iter().map(|a| Atom::row(a)));
        // An instance whose `_` nothing fixed has the installer's ambient region; one with an
        // owner field binds its own.
        if let Some(r) = &state_region {
            sig.region = Some(r.name().to_string());
        } else if !sig.role.allocator() && sig.region.as_deref() == Some(AMBIENT) {
            sig.region = Some(installer_amb.to_string());
        }
        self.mute -= 1;
        let handler_scope = std::mem::replace(&mut self.scope, saved);
        // The instance depends on what its fields borrow, the owners of the regions they do not
        // own, and the capabilities it was given; its state is what op results borrow. Both end
        // with the `with` (R-Escape). The region an owner field brings is the instance's own
        // (R-Home clause 15).
        let mut deps = ctor_args.all_origins();
        deps.extend((ctor_args.tys.iter()).flat_map(|t| self.region_owners(ctx, flow, t)));
        deps.extend(inst.iter().filter_map(|c| c.node));
        if let Some(r) = &state_region
            && let Some(id) = ctx.region_binder(r.name())
        {
            deps.remove(&id);
        }
        let owns = own_region.is_some() || state_region.is_some();
        // The handler's region binders as this `with` instantiates them.
        let mut regions = handler_scope.rparam_ids;
        if let Some(r) = &own_region {
            regions.insert(SELF_REGION.to_string(), r.name().to_string());
        }
        // The glue of what the clauses and `finally` destroy at a type parameter runs in them,
        // which see none of the region storage it writes, as in a callee (R-Spawn clause 13).
        let glue = self.glue_puts((ctx, flow), (destroyed, &sub));
        let glue_puts: BTreeSet<Storage> =
            glue.iter().flat_map(|(_, puts)| puts).cloned().collect();
        // What the arguments and Δ_inst hand the handler's code, generic in its parameters
        // (R-Spawn clause 15).
        let inst_of = (&sub[..], &regions);
        let given = (&ctor_args, &inst[..]);
        self.install_handing((ctx, flow), (h, &facts), inst_of, given, glue, span);
        let reaches_params = self.state_reaches_params(h, &sub);
        let before = WithSite {
            inst: &inst,
            own: (None, ctx.level),
            sub: &sub,
            regions: &regions,
            unfixed: &unfixed,
            reaches_params,
            body: None,
            answer: BTreeMap::new(),
        };
        let mut pre = self.site_precheck(h, &facts, &before);
        pre.puts.extend(glue_puts.iter().cloned());
        sig.writes_behind |=
            reaches_params && self.writes_params(&sub, facts.puts.values().flatten());
        let uid = self.uid();
        let mut info =
            self.instance_cap(ctx, flow, (h, cap, uid), &inst, sig, deps, owns, &mut pre);
        let [node, state] = [info.node, info.state].map(|n| n.expect("instance nodes"));
        // An instance given an `&mut` may write through it whenever it is entered (R-Spawn).
        if ctor_args.tys.iter().any(|t| self.has_mut_borrow(t)) {
            ctx.locals[node].set_ty(Ty::Borrow(Mutability::Mut, Box::new(Ty::Unit), None));
        }
        // A field that holds an owner is the state's: the state's drop at every exit of the
        // `with` releases it (`run_finally`), through the backings its constructor argument
        // brings (R-Owner clause 5, decision 704).
        let state_held: Vec<(Ty, BTreeSet<usize>)> = (fpts.iter().zip(&ctor_args.origins))
            .filter(|(t, _)| self.releases(t))
            .map(|(t, o)| (t.clone(), o.clone()))
            .collect();
        // Handler code sees its fields as a callee sees its parameters: clauses or `finally`
        // that allocate through, release or destroy an owner a field holds run the backings its
        // constructor argument brought, instantiated as a call instantiates `enters_backings`.
        // Entering the instance enters the clauses' (`entry_check`), but they stay out of its
        // Δ_inst (`reach`), whose tokens its own portability covers; `finally` enters its own at
        // each exit (`FinallyRun::backs`) (decision 708). An argument's owner whose backing this
        // code does not see is its caller's to enter (`backing_reach`).
        let both = facts.marks.both(&facts.fin_marks);
        let what = format!("`{handler}`");
        // A field an op's declared result may lend (`op_results`) is lent to the code
        // performing it, which may run what it carries: its clauses use it. A field that carries
        // where a result may (`Carry::held`, of the types as this `with` instantiates them),
        // whose backing that code may enter. A field of this code's type parameter brings what
        // its instantiating code made, whose glue that code charges (`destroyed_tparams`).
        let lent = self.op_results(&info.sig);
        let lent = lent.as_deref().unwrap_or(&[]);
        let held = |me: &Self, t: &Ty| me.idx.carry(t).held;
        let lent_owners: BTreeSet<usize> = (fpts.iter().enumerate())
            .filter(|(_, t)| held(self, t) && lent.iter().any(|r| held(self, r)))
            .map(|(i, _)| i)
            .collect();
        let state_backs = |me: &mut Self, ctx: &mut Ctx, used: BTreeSet<usize>| {
            let at = (None, span, what.as_str());
            let e = me.enter_arg_backings(ctx, flow, used, ctor_args.parts(), at);
            let out: BTreeSet<usize> = e.enters.iter().chain(&e.backs).copied().collect();
            out
        };
        // Entering it runs what entering its Δ_inst runs as backings, and its clauses' own: the
        // backings of the owners they use or its ops lend, and its `Slots` table's, through
        // which `task` allocates frames (R-FrameAlloc clause 1; one out of view as its
        // stand-in), as `state_carried` below holds their rows.
        let mut backs: BTreeSet<usize> =
            inst.iter().flat_map(|c| c.backs.iter().copied()).collect();
        let used = facts.marks.backed_owners();
        backs.extend(state_backs(self, ctx, &used | &lent_owners));
        for (t, o) in fpts.iter().zip(&ctor_args.origins) {
            if !matches!(t, Ty::Slots(..)) {
                continue;
            }
            let carried = self.carried(ctx, flow, o);
            backs.extend(carried.known.iter().flat_map(|b| b.entered()));
            if carried.unseen.is_some() {
                backs.insert(self.stand_in(ctx, flow.reach(o), false));
            }
        }
        info.backs = Rc::new(backs);
        let fin_used = facts.fin_marks.backed_owners();
        // It writes what those clauses write, as an instance writes what its Δ_inst's do
        // (R-Spawn clauses 13, 26): its own clauses see none of it (`CapInfo::own_puts`).
        let state_puts = |ctx: &Ctx, used: &dyn Fn(usize) -> bool| -> BTreeSet<Storage> {
            // Past a wrong count (W-Arity) an argument has no field.
            (ctor_args.origins.iter().take(fpts.len()).enumerate())
                .filter(|(i, _)| used(*i))
                .flat_map(|(_, o)| ctx.backings(flow, o))
                .flat_map(|b| b.reached_puts().cloned())
                .collect()
        };
        let runs = |i: usize| {
            // One given past the fields is W-Arity's to refuse.
            let table = fpts.get(i).is_some_and(|t| matches!(t, Ty::Slots(..)));
            used.contains(&i) || lent_owners.contains(&i) || table
        };
        let clause_puts = state_puts(ctx, &runs);
        let fin_owner_puts = state_puts(ctx, &|i| fin_used.contains(&i));
        if !clause_puts.is_empty() {
            Rc::make_mut(&mut info.puts).extend(clause_puts);
        }
        info.fields = Rc::new(ctor_args.tys.clone());
        let fin_backs = state_backs(self, ctx, fin_used);
        // What its code runs through the values its state holds is the instance's as its
        // Δ_inst is (R-BoundSupply clause 2): the backings of the owners its clauses use or its
        // ops lend and the backing of its `Slots` table, in which the table's slot array and
        // task frames lie (R-FrameAlloc clause 1), each with its clause row, or, carried from
        // this code's caller, the atom it is charged as (R-Owner clause 7). The clauses' are its
        // clause row; `finally`'s run at the `with`, whose effect has every one's atom as it has
        // Δ_inst's.
        // Each carrier by identity too (`Eff::record_run`), and what a field brings from this
        // code's caller as a stand-in, so an extent around the `with` holds them by themselves.
        let mut runs: Vec<CapInfo> = Vec::new();
        let mut unseen: Vec<BTreeSet<usize>> = Vec::new();
        let mut state_carried = |me: &Self, ctx: &Ctx, m: &StateMarks, ops: bool| {
            let backed = m.backed_owners();
            let mut out: Vec<(Atom, Vec<Atom>)> = Vec::new();
            for (i, (t, o)) in fpts.iter().zip(&ctor_args.origins).enumerate() {
                let used = backed.contains(&i) || (ops && lent_owners.contains(&i));
                if !used && !matches!(t, Ty::Slots(..)) {
                    continue;
                }
                let carried = me.carried(ctx, flow, o);
                for c in &carried.known {
                    out.push((c.sig.atom(), c.sig.row.iter().cloned().collect()));
                    runs.push((*c).clone());
                }
                if !carried.brought() {
                    continue;
                }
                unseen.push(flow.reach(o));
                // A field brings an owner's `Alloc`.
                out.push((Atom::named(Role::Alloc.effect()), Vec::new()));
            }
            out
        };
        let clause_carried = state_carried(self, ctx, &facts.marks, true);
        let fin_carried = state_carried(self, ctx, &facts.fin_marks, false);
        let row = &mut Rc::make_mut(&mut info.sig).row;
        for (atom, r) in &clause_carried {
            row.insert(atom.clone());
            row.extend(r.iter().cloned());
        }
        let carried_atoms: BTreeSet<Atom> = (clause_carried.into_iter())
            .chain(fin_carried)
            .map(|(a, _)| a)
            .collect();
        let stand_ins: Vec<usize> = (unseen.into_iter())
            .map(|nodes| self.stand_in(ctx, nodes, false))
            .collect();
        let my_level = ctx.level;
        let bound = Binding::Cap(Box::new(info.clone()));
        ctx.seats.insert(info.uid, Seat::With(my_level));
        ctx.scopes.push(vec![(cap.to_string(), bound)].into());
        ctx.with_scopes.push(ctx.scopes.len());
        ctx.level = ctx.level.inner();
        ctx.withs.push(my_level);
        if h.finally.is_some() {
            ctx.cleanups
                .push(cleanup(h, &facts, &sub, &inst_caps, &info, node));
        }
        // The instance reads what its fields borrow on another strand while the body runs: the
        // body is a parent writing beside a cross-thread child (R-Spawn clause 21).
        let beside = (both.fields.beside.map(|at| (node, at, false)))
            .or(both.fields.branched.map(|at| (node, at, true)));
        ctx.beside.withs.extend(beside);
        let fixed_ty = match &hi.answer {
            Answer::Fixed(t, _) => Some(answer_at(t, &regions, &sub)),
            Answer::Open(_) => None,
        };
        // Abort paths recorded before the `with` do not cross it; after the body, those that
        // stopped here are the body's aborts past it, which run the `with`'s exit on their way.
        let earlier = std::mem::take(&mut flow.aborted);
        let earlier_unwinding = std::mem::take(&mut flow.unwinding);
        // Nor did the structured exits taken before it, which never entered the instance.
        let earlier_exits = std::mem::take(&mut flow.exits);
        // An abort to this `with` from a `fallible` clause carries its `abort` value, at the type
        // the clauses fix, borrowing what the fields borrow where a clause's value may.
        if let Some(t) = &fixed_ty {
            let deps = facts.returned.deps.then_some(node);
            ctx.answers.push((my_level, t.clone(), deps));
        }
        let mut body_info = self.check_block_typed(ctx, flow, body, fixed_ty.as_ref().or(exp));
        if fixed_ty.is_some() {
            ctx.answers.pop();
        }
        // The body's structured exits past the `with`: one may leave a body a clause or
        // `finally` resumed only if the body may suspend on this handler.
        let body_exit = (flow.exits.values().flat_map(|(_, vals)| vals))
            .map(|v| v.span)
            .next()
            .filter(|_| body_info.eff.susp.contains(&my_level));
        if h.finally.is_some() {
            ctx.cleanups.pop();
        }
        if beside.is_some() {
            ctx.beside.withs.pop();
        }
        ctx.withs.pop();
        ctx.level = ctx.level.outer();
        // The `with` is left normally or by an abort to it; past it, either path may have run.
        // A structured exit crossing an inner `with` runs its `finally` on the exit's path, whose
        // aborts to this `with`, or crossing it, are paths of this `with` like the body's.
        self.claim_exit_aborts(ctx, flow, my_level, span);
        if let Some(aborted) = flow.aborted.remove(&my_level) {
            self.absorb(ctx, flow, aborted, span);
        }
        // The clauses and `finally` run at each exit (normal, by an abort, by a structured
        // exit) on what the instance node reaches there: what its fields borrow, joined with
        // what they borrowed wherever the body entered it (`entry_check`).
        let crossing = flow.unwinding.get(&my_level).into_iter().flatten();
        let lent: BTreeSet<usize> = std::iter::once(&*flow)
            .chain(flow.aborted.values())
            .chain(crossing.map(|(_, u)| &u.state))
            .chain(flow.exits.values().map(|(f, _)| f))
            .flat_map(|st| st.reach(st.origins(node)))
            .collect();
        // `finally` runs the `held` tasks the body handed over: what they depend on must still
        // be owned there (R-Held, R-Escape).
        let tasks: Vec<usize> = (ctx.scopes.last().expect("the `with`'s scope").iter())
            .filter_map(|(_, b)| match b {
                Binding::Local(id) => Some(*id),
                Binding::Cap(_) | Binding::Region(_) => None,
            })
            .collect();
        let pending: Vec<usize> = (tasks.iter().copied()).filter(|&id| flow.get(id)).collect();
        self.run_held(ctx, flow, &tasks, body.end);
        let (bty, beff) = (&body_info.ty, &body_info.eff);
        // ω_body': edges to this handler are handled here, and so is the migration of its S
        // edges, which moves nothing below the `with` (R-Migrate clause 3).
        let mut handled = beff.without_level(my_level);
        handled.settle(info.uid);
        handled.takes.retain(|t| t.cap != info.uid);
        // R-FrameAlloc clause 8: a clause that cancels outside its tail position holds its frame
        // while the cancelled body unwinds; cleanup that suspends on this instance runs a clause
        // again above it, and with no `Alloc` in Δ_inst that frame has nowhere to come from.
        let cancelled = beff.aborts.contains(&my_level);
        let suspends = beff.cleanup_on.contains(&info.uid);
        if let Some(at) = facts.cancel_nests
            && cancelled
            && suspends
        {
            self.err_noted(
                Rule::FrameAlloc,
                span,
                format!("this body's cleanup may suspend on `{handler}` while a clause's `cancel` unwinds it, nesting a second clause frame: `{handler}` takes an `Alloc` capability for it"),
                vec![Note {
                    span: at,
                    msg: "this `cancel` keeps the clause's frame live across the unwinding".into(),
                    surface: Some("the code waiting on this operation is unwound here, while the clause's frame stays live".into()),
                }],
            );
        }
        let body_aborts = handled.aborts.clone();
        let body_aborts_why = handled.aborts_why(|_| true);
        // The `with`'s value: the body's, at the answer type a clause fixes (W-Type).
        let with_ty = match (&fixed_ty, &hi.answer) {
            (Some(t), Answer::Fixed(_, at)) => self.fixed_answer((t, *at), handler, bty, body.span),
            _ => bty.clone(),
        };
        // R-Clause clause 13: a cancelled body ends with no value, so where the handler may
        // resume one, its cleanup's suspension or a task of its table, the answer is `()`.
        let table = h.fields.iter().any(|f| matches!(f.ty, Ty::Slots(..)));
        let answers = match with_ty {
            Ty::Unit | Ty::Error => None,
            _ => resumes_cancelled(h, table),
        };
        // What a callback parameter does as cleanup is the closure's its caller supplies: where
        // the body's may not suspend here, neither may that one's (R-Envelope clause 5).
        if cancelled && !suspends && (facts.cancel_nests.is_some() || answers.is_some()) {
            for (g, i, _) in (beff.cleanup_handed.iter()).filter(|(_, _, u)| *u == info.uid) {
                let quiet = BTreeSet::from([*i]);
                ctx.pin_callbacks(
                    [g],
                    &Pin {
                        quiet,
                        ..Pin::default()
                    },
                );
            }
        }
        if (cancelled && suspends || table)
            && let Some(at) = answers
        {
            let held = match table {
                true => "holds a table of continuations",
                false => "may be resumed in this body's cleanup, which may suspend on it",
            };
            self.err_noted(
                Rule::Type,
                body.span,
                format!("`{handler}` may cancel this body and {held}: a cancelled body ends with no value, so its answer type is `()`, not `{with_ty}`"),
                vec![Note {
                    span: at,
                    msg: "this may cancel the body".into(),
                    surface: None,
                }],
            );
        }
        // The clauses see the body only as they assume it (R-Clause): its type, the one a clause
        // fixes or its own under the answer bound, and its effect past this `with`, which their
        // `resume` runs, under the resume envelope. The same lacks instantiate their facts here.
        let answer = self.answer_lacks(fixed_ty.as_ref().unwrap_or(&with_ty), body.span);
        self.view_check(&iface, handler, (bty, &answer, &handled), body_exit, span);
        // Under a quiet bound a clause may destroy the body's value at `R`, where the body enters
        // the instance (a clause runs only there): this `with` destroys its type there, as a call
        // does a type argument its callee destroys (R-TypeBound clause 9). This unit's type
        // parameters in it are destroyed here, and what its glue runs
        // with no capability is the `with`'s (`glue_reach`). A clause releases an owner the value
        // is or holds by that `destroy`, by dropping it under a `forget` bound (R-Owner clause
        // 10), or by either at a type a clause fixes, which it sees: through its backings, which
        // run where that clause's code does, at the exit (R-Owner clause 9).
        let (mut answer_release, mut answer_unseen) = (Eff::default(), Vec::new());
        if beff.enters.contains(&info.uid) {
            let released = match &hi.answer {
                Answer::Open(k) => {
                    if k.quiet {
                        let dr = self.drop_row(bty);
                        self.note_destroyed(ctx, &dr, None);
                        instances = instances.join(self.glue_reach(bty));
                    }
                    k.quiet || k.destr == Destr::Forget
                }
                Answer::Fixed(..) => true,
            };
            if released && self.idx.carry(bty).released() {
                let how = "a clause's release of the `with`'s value";
                let origins = (&body_info.origins, NO_ARGS);
                answer_release = self.backing_entry(
                    ctx,
                    flow,
                    origins,
                    (None, span),
                    (Role::Free, Some(bty)),
                    how,
                );
                // What the value carries runs there too, in the `with`'s effect with its state's
                // (below), so an extent around the `with` holds it (R-BoundSupply clause 2): the
                // backings in view of the owners it is or holds, by identity, as every
                // destruction records them, and the stand-in of an owner this code was handed,
                // made by that release.
                let known = self.carried(ctx, flow, &body_info.origins).known;
                runs.extend(known.into_iter().cloned());
                let unseen = answer_release.backs.iter().copied();
                answer_unseen.extend(unseen.filter(|&u| ctx.is_stand_in(u)));
            }
        }
        let after = WithSite {
            inst: &inst,
            own: (Some(&info), my_level),
            sub: &sub,
            regions: &regions,
            unfixed: &unfixed,
            reaches_params,
            body: Some(&handled),
            answer,
        };
        let AtExit {
            mut esc,
            puts,
            fin,
            fin_puts,
            fin_span,
            moves,
            held,
            admitted,
        } = self.site_exit(ctx, &facts, &after, handler, span);
        // The clauses hold the `Free` of a frame chunk taken from a Δ_inst capability across a
        // move of that frame (`holds_frames`): where this body moves it, that `Free` moves. A
        // nested clause run is made only by a body that may suspend on `cap` again.
        let once = super::walk::suspends_once(body, cap);
        let holds: BTreeMap<usize, Fact> = (facts.holds_frames.iter())
            .filter(|((_, nested), _)| !(*nested && once))
            .fold(BTreeMap::new(), |mut out, ((j, _), why)| {
                (out.entry(*j).or_default()).extend(why.iter().cloned());
                out
            });
        if !holds.is_empty() {
            let refs: Vec<&CapInfo> = inst.iter().collect();
            let doing = format!("`{handler}`'s clauses");
            let at = |me: &Self, why: &Fact| me.site_fact(why, &after);
            self.holds_frames_at(ctx, flow, &holds, &refs, &at, (span, &doing));
            // The resumed body's callback calls move such a frame too where the closure its
            // caller supplies migrates, a move only that caller sees: a frame held across the
            // resumed body's move holds its frame capability's `Free` in their pins (R-Migrate
            // clauses 2 and 8), unless that capability is a region owner's, which is portable.
            let mut pin = Pin::default();
            let resumed = |why: &&Fact| why.iter().any(super::eff::resume_moves);
            let across = (holds.iter()).filter(|(_, why)| resumed(why));
            for (j, _) in across.filter(|_| !beff.calls.is_empty()) {
                let Some(&c) = refs.get(*j) else {
                    continue;
                };
                if ctx.owner_token(c) {
                    continue;
                }
                if let Some((why, fact)) = self.token_unportable(ctx, flow, c, &mut pin.nodes) {
                    let name = ctx
                        .cap_name(c.uid)
                        .map_or("the capability supplied".to_string(), |n| format!("`{n}`"));
                    let msg = format!(
                        "a callback this body runs may move the task to another thread while a frame {doing} run is a chunk of {name}, which takes it back where that frame ends, {why}"
                    );
                    pin.why.push((span, msg, fact));
                }
            }
            if !pin.why.is_empty() {
                ctx.pin_callbacks(&beff.calls, &pin);
            }
        }
        // The clauses' or `finally`'s code on the path of an abort through a Δ_inst capability
        // may move the task while that abort carries its value (`holds_aborts`): where this
        // body's supply moves it, that value moves (R-Migrate clause 3).
        for (j, why) in &facts.holds_aborts {
            let moves = self.site_fact(why, &after);
            let Some(g) = inst.get(*j).filter(|_| !moves.is_empty()) else {
                continue;
            };
            let doing = format!(
                "`{handler}`'s clauses may move the task to another thread on the path of an abort through `{}`",
                ctx.cap_name(g.uid).unwrap_or_default()
            );
            self.abort_hold_check(ctx, flow, g, &moves, (span, &doing));
        }
        // A resumed body runs its callback calls in the clauses and `finally` (R-Envelope):
        // under the edges the resume envelope admits, and, where it admits no migration (the
        // clauses or `finally` hold across `resume` what may not move), pinned there, as
        // `view_check` holds the body's own code (R-Migrate clause 7).
        if let Some(admitted) = admitted {
            ctx.restrict_callbacks(&beff.calls, admitted);
        }
        if iface.handler.as_ref().is_some_and(|hi| !hi.resume.migrates) {
            let pin = Pin {
                why: vec![(
                    span,
                    format!(
                        "`{handler}`'s `resume` runs this body's calls of the callback, and its resume envelope admits no migration there"
                    ),
                    fixed(),
                )],
                ..Pin::default()
            };
            ctx.pin_callbacks(&beff.calls, &pin);
        }
        // What the fields borrow, held by the clauses or `finally` across a migration point, must
        // be portable, as a callee's borrow parameter's referent is (R-Migrate, `holds_params`).
        if !moves.is_empty() {
            ctx.mark_migrated(lent.iter().copied(), &moves);
            if let Some(d) = lent.into_iter().find(|&o| !self.shallow_portable(ctx, o)) {
                let msg = format!(
                    "`{handler}`'s clauses or `finally` may move the task to another thread while they hold what its fields borrow, which borrows {}",
                    ctx.non_portable_storage(d)
                );
                let why = self.portable_cause(ctx, d);
                self.err_blamed(Rule::Migrate, span, msg, Vec::new(), vec![moves, why]);
            }
        }
        // An owner a field holds, held by the clauses or `finally` across a migration point,
        // goes on using the backing its constructor argument brought on the thread the task
        // moved to: that argument is held as a callee's owner parameter's is (R-Migrate,
        // `held_args_check`; decision 714).
        let what = format!("a clause or the `finally` of `{handler}`");
        self.held_args_check(ctx, flow, held, |_| false, &ctor_args.origins, span, &what);
        // `finally` reads the fields, and so does a suspending clause's code that runs after
        // its `resume` or `cancel` returns (`runs_at_exit`): what they borrow must still be
        // owned (R-Escape clause 9). A tail `resume` or `cancel` leaves none to run.
        let drives_on = runs_at_exit(h);
        if h.finally.is_some() || drives_on {
            self.cap_use(ctx, flow, &info, cap, span);
        }
        ctx.scopes.pop();
        ctx.with_scopes.pop();
        let crossing_at = handled.edge_site(ONLY_A);
        let mut eff = handled;
        eff.join(ctor);
        // W-Root clause 1, R-GroundCharge: installing a feature handler asks the root's `Cpu`
        // it is given and halts where the CPU lacks the feature, here: a use of that capability,
        // charged its atom and `{halt}`, whatever the CPU answers.
        if prelude::Feature::of_handler(h).is_some()
            && let Some(c) = inst.first()
        {
            self.ground_sites.insert(span);
            eff.atoms.insert((Atom::Ground(GroundAtom::Halt), OUTER));
            eff.atoms.insert((c.sig.atom(), c.level));
            eff.caps.insert(c.uid);
        }
        // R-FrameAlloc clauses 6 and 8: where the body enters the instance, the frames its
        // clauses nest are chunks of Δ_inst capability `j`, taken
        // there: a use of `j` by this code, recorded by identity as an op its clauses perform
        // on Δ_inst is (ω_esc), so a closure installing the handler captures `j` (R-Spawn
        // clause 6; decision 7610).
        let frame_cap = frames.or(facts.cancel_nests.and(self.idx.frame_cap(&h.caps)));
        if let Some(j) = frame_cap
            && beff.enters.contains(&info.uid)
        {
            eff.caps.insert(inst[j].uid);
        }
        // Region storage written at every exit of the `with`: by `finally`, and by the code a
        // suspending clause runs after its `resume`, at the end of the body, what its op's
        // arguments brought it included (R-Spawn).
        let mut exit_puts = fin_puts;
        exit_puts.extend(fin_owner_puts);
        if h.finally.is_some() {
            exit_puts.extend(glue_puts);
            // What it performs on, or supplies to other code, writes there as at any perform.
            for c in inst.iter().chain([&info]) {
                if fin.caps.contains(&c.uid) || fin.enters.contains(&c.uid) {
                    exit_puts.extend(c.puts.iter().cloned());
                }
            }
        }
        if drives_on {
            exit_puts.extend(info.puts.iter().cloned());
            exit_puts.extend(puts);
        }
        // What every exit's code enters: `finally`'s effect, the backings of the owners the
        // state holds that `finally` uses, and, when a clause's code after its `resume` or
        // `cancel` runs there (`drives_on`), the Δ_inst and backings a perform of its op enters
        // (`CapInfo::reach`, `CapInfo::backs`): that code performs on them there. The own
        // instance is not entered: a borrow of its state past the exit is R-Escape.
        let mut exit_entry = fin.clone();
        let mut exit_backs = fin_backs;
        if drives_on {
            exit_entry.enters.extend(info.reach.keys().copied());
            exit_backs.extend(info.backs.iter().copied());
        }
        exit_entry.enters.extend(exit_backs.iter().copied());
        exit_entry.backs.extend(exit_backs);
        exit_entry.join(answer_release);
        // `finally` runs at the `with` site, after the body: its outer edges are taken there,
        // with the body's result held until the `with` delivers it.
        // Δ_inst that `finally` names was held at the body's migration points; the rest was not.
        let inst_used: Vec<usize> = (inst.iter().map(|c| c.uid))
            .filter(|u| fin.caps.contains(u))
            .collect();
        // Code of the instance runs at every exit when it has any (`finally`, a clause's code
        // after its `resume`), writing through the `&mut`s its state holds (R-Loan clause 15).
        // Its fields' glue runs only in `finally`: state that needs destruction and has none is
        // W-ExplicitDrop.
        let writer = (h.finally.is_some() || drives_on).then_some(node);
        self.exits_beside(ctx, flow, (&exit_entry, &exit_puts), &pending, span);
        let run = FinallyRun {
            handler,
            eff: &fin,
            inst_used: &inst_used,
            puts: &exit_puts,
            state: &state_held,
            entry: &exit_entry,
            writer,
            reader: reads_at_exit(h).then_some(node),
        };
        // ω_esc: clause edges through outer capabilities propagate past the `with`; an abort
        // to this `with` itself ends there. A clause that runs on its perform site took its own
        // aborts at each perform of its op (`CapInfo::escapes`); those of the clauses that run
        // at the delimiter, and of the bodies clauses resume, are taken here, before the
        // `with`'s exit: an abort among them crosses it, and stops here for `unwind_past`.
        esc.aborts.retain(|t| *t < my_level);
        ctx.withs.push(my_level);
        self.point_check(
            ctx,
            flow,
            (&esc, &[]),
            span,
            &format!("a clause of `{handler}`"),
        );
        // A structured exit crossing the `with` runs its clauses where a `finally` it ran
        // performs on it, with the children pending at the exit (`close_exit_scopes`): the
        // exit's path takes the clause point too, and its aborts are this `with`'s.
        let crossing = ctx.crossing_exits(flow);
        for t in crossing {
            let (mut ef, vals) = flow.exits.remove(&t).expect("a crossing exit");
            let what = format!("a clause of `{handler}` the exit's cleanup runs");
            self.point_check(ctx, &mut ef, (&esc, &[]), span, &what);
            flow.exits.insert(t, (ef, vals));
        }
        self.claim_exit_aborts(ctx, flow, my_level, span);
        ctx.withs.pop();
        esc.susp.retain(|t| *t < my_level);
        let end = WithEnd {
            what: "this `with`",
            gone: [node, state],
            span,
            moved: info.sig.attrs.policy == Policy::Strict
                && body_info.eff.susp.contains(&my_level),
        };
        // The `with`'s value, which a clause may produce at the answer type when the body is
        // `!`, is held while its exit runs, which may end the loans it holds.
        let value = (&with_ty, &body_info.origins, body.span);
        let (exit_eff, held) = self.leave_with(ctx, flow, (&run, &tasks), &end, value, with_id);
        body_info.origins = held;
        for (t, ab) in earlier.into_inner() {
            self.join_aborted(ctx, &mut flow.aborted, t, ab, span);
        }
        for (stop, paths) in earlier_unwinding.into_inner() {
            for (key, u) in paths {
                self.join_unwinding(ctx, &mut flow.unwinding, stop, key, u, span);
            }
        }
        for (t, (ef, vals)) in earlier_exits.into_inner() {
            self.join_exit(ctx, &mut flow.exits, t, ef, vals, span);
        }
        // What the instance runs past its Δ_inst: an op on each capability it was given or its
        // state carries, and what its clauses run with none. A capability's own clause row is
        // its installer's, charged at that `with` or bounded where it is supplied
        // (R-BoundSupply), as for a call's capability arguments (`call_eff`): a bound's row is
        // no fact of this code (R-Bound).
        for c in &inst {
            eff.atoms.insert((c.sig.atom(), OPAQUE));
            if c.level == OPAQUE {
                eff.atoms
                    .extend(c.sig.row.iter().map(|a| (a.clone(), OPAQUE)));
            }
        }
        eff.atoms
            .extend(carried_atoms.into_iter().map(|a| (a, OPAQUE)));
        // And each one its state carries, by identity, as its atom says it runs it.
        for c in &runs {
            eff.record_run(c);
        }
        eff.backs.extend(stand_ins);
        eff.backs.extend(answer_unseen);
        let ambient = self.unit_reach(Unit::Handler(&h.name)).ambient;
        for a in ambient.iter() {
            eff.atoms.insert((Atom::row(a), OPAQUE));
        }
        // The glue of what the clauses and `finally` destroy, run with no capability: as a
        // call's, its divergence is this code's (R-NoAmbient).
        eff.charge_reach(&instances, OPAQUE);
        // What that glue does over the capabilities supplied for its pool, as at a call (R-Loan,
        // R-NoReentry); the `with` holds no receiver loan of its own where it runs.
        self.pool_glue_met(ctx, flow, pool_glue, &mut eff);
        // An abort may cross the `with`: the body's, or one of ω_esc's. `finally` runs as cleanup
        // on it, which cannot unwind (R-OnAbort), and what it suspends on, a `cancel` unwinding
        // through here re-enters.
        let crosses = !body_aborts.is_empty() || !esc.aborts.is_empty();
        if crosses {
            eff.cleanup_on.extend(fin.susp_on.clone());
        }
        if h.finally.is_some() && !fin.aborts.is_empty() {
            if crosses {
                let notes = vec![Note {
                    span,
                    msg: format!("an abort may cross this `with` of `{handler}`"),
                    surface: None,
                }];
                let at = crossing_at.or_else(|| esc.edge_site(ONLY_A));
                let mut crossing = body_aborts_why;
                crossing.extend(esc.aborts_why(|_| true));
                self.finally_aborts(handler, (&fin, fin_span), notes, (at, crossing));
            }
            // Callbacks the body calls are crossed by the same cleanup: they must not abort.
            ctx.restrict_callbacks(&beff.calls, NO_ABORT);
        }
        self.record_way(fin.takes.iter(), span, &eff::Taking::Finally(handler));
        self.record_way(esc.takes.iter(), span, &eff::Taking::Clause(handler));
        eff.join_here(fin);
        eff.join(exit_eff);
        // A callback parameter a clause runs is no parameter of this code: its closure is a
        // perform's inside this `with`, which charged it there.
        esc.calls.clear();
        eff.join_here(esc);
        // Where a clause's value may be the `with`'s, a `fn` value names no one code (W-FnValue).
        if matches!(hi.answer, Answer::Fixed(Ty::Fn(_), _)) {
            body_info.closure = None;
        }
        let mut out = ExprInfo {
            eff,
            ty: with_ty,
            ..body_info
        };
        // A clause's value is the `with`'s: it may hold what the handler's fields borrow.
        if facts.returned.deps {
            out.origins.extend(flow.origins(node).iter().copied());
        }
        // Or an op result of a Δ_inst capability: a borrow of its state, or of one it reaches.
        if facts.returned.inst {
            out.origins.extend(ctx.states_of(&info.reach));
        }
        flow.set(node, false);
        flow.set(state, false);
        ctx.seats.remove(&info.uid);
        self.with_exit(ctx, flow, &end, (&out.ty, &out.origins));
        out
    }

    /// `finally` runs where a `with` is left, on `flow`: the Δ_inst it uses there, the `held`
    /// tasks it runs (`tasks`), with `values` held, each its type, origins and where it was
    /// evaluated, named by `label`, and the region storage it writes. Then the state is
    /// dropped, releasing the owners its fields hold (`release_value`). Returns the loans its
    /// entry meets (R-Loan) and what the releases enter, and what each value holds once the
    /// exit's code ran: a loan that code's writes ended is its dead generation there.
    fn run_finally(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (run, tasks): (&FinallyRun, &[usize]),
        values: &[(&Ty, &BTreeSet<usize>, Span)],
        label: &dyn Fn() -> String,
        span: Span,
    ) -> (Eff, Vec<BTreeSet<usize>>) {
        let what = format!("the `finally` of `{}`", run.handler);
        self.stale_use(ctx, flow, run.inst_used.iter().copied(), span, &what);
        // The `held` tasks the body handed over run here, driven by `finally` (R-Held clause 8):
        // their code runs the backings of the owners it allocates through or releases
        // (`Task::backs`) for the code at this exit, as a closure called here would.
        let task_backs: VecSet<usize> = (tasks.iter())
            .flat_map(|&id| ctx.locals[id].task_backs.iter().copied())
            .collect();
        self.run_held(ctx, flow, tasks, span);
        let mark = ctx.pending.len();
        let mut held = Vec::new();
        for &(ty, origins, at) in values {
            let info = ExprInfo::of(ty.clone()).with_origins(origins.clone());
            let m = ctx.hold(flow, &info, label, at);
            held.push(ctx.pending.get(m).copied());
        }
        // Its code writes through the `&mut`s the state holds, ending every loan of what they
        // point to but theirs, the held values' included (R-Loan clause 15).
        if let Some(node) = run.writer {
            let cause = || {
                let h = run.handler;
                format!("the exit of the `with` of `{h}`, whose code writes it through its state")
            };
            self.instance_ends_loans(ctx, flow, (node, &BTreeSet::new()), cause, span);
        }
        // It enters what it performs on, Δ_inst's instances through theirs (R-Loan), the
        // backings of the owners the state holds that it uses, what a clause's code after its
        // `resume` performs on here (`FinallyRun::entry`) and the backings its tasks run.
        let with_tasks = (!task_backs.is_empty()).then(|| {
            let mut e = run.entry.clone();
            e.enters.extend(task_backs.iter().copied());
            e.backs.extend(task_backs);
            e
        });
        let entry = with_tasks.as_ref().unwrap_or(run.entry);
        let mut out = Eff {
            loans: self.run_point(ctx, flow, (run.eff, Use::entering(entry)), span, &what),
            ..Eff::default()
        };
        let after = (held.iter().zip(values))
            .map(|(p, (_, o, _))| p.map_or_else(|| (*o).clone(), |p| flow.origins(p).clone()))
            .collect();
        for (ty, origins) in run.state {
            let state = Released::Value(format!("the state of `{}`", run.handler));
            let at = (self.at.map(Point::At), span);
            out.join(self.release_value(ctx, flow, (ty, origins), state, at));
        }
        ctx.release(flow, mark);
        for r in run.puts {
            self.region_write(ctx, flow, r.clone(), span);
        }
        (out, after)
    }

    /// R-Escape at an exit `what` taken in state `flow` to a target whose scope is
    /// `target_scope`: the code each `with` it crosses runs there (`reads_at_exit`) reads what
    /// the fields borrow, which must still be owned, as at the `with`'s end (`check_with`'s
    /// `cap_use`; R-With clause 16). Asked where the exit is taken:
    /// its state is joined with the target's other exits, some of which never entered the
    /// `with`. A loan ended by then is `ended_state_loan`'s, since a `with` crossed first may
    /// end one too.
    pub(super) fn crossed_withs_use(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        (what, target_scope): (&str, usize),
        span: Span,
    ) {
        for &d in ctx.with_scopes.iter().rev().filter(|&&d| target_scope < d) {
            let of = (ctx.scopes.get(d - 1).and_then(|s| s.iter().next()))
                .and_then(|(_, b)| match b {
                    Binding::Cap(c) => Some((c.node?, self.idx.handler(c.handler.as_deref()?)?)),
                    _ => None,
                })
                .filter(|(_, h)| reads_at_exit(h));
            if let Some((node, h)) = of {
                self.state_lost(ctx, flow, (node, &h.name), what, span);
            }
        }
    }

    /// R-Escape: the exit code of the `with` of `handler`, whose instance is `node`, runs on
    /// `flow`, left by `what`, where a value its fields borrow is gone.
    fn state_lost(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        (node, handler): (usize, &str),
        what: &str,
        span: Span,
    ) {
        let of = BTreeSet::from([node]);
        if let Some(o) = self.lost_dep(ctx, flow, (&Ty::Unit, By::Exit), &of, None) {
            let msg = format!(
                "the exit of the `with` of `{handler}`, which {what} runs, depends on {}: let the `with` answer what to do next, and do it after the `with`",
                ctx.locals[o].lost()
            );
            self.err(Rule::Escape, span, msg);
        }
    }

    /// R-Loan where a path leaves the `with` early, on its state `flow`: the instance's code
    /// that runs there (`FinallyRun::reader`) reads what the fields borrow, no loan of which may
    /// have ended.
    fn ended_state_loan(&mut self, ctx: &Ctx, flow: &Flow, run: &FinallyRun, span: Span) {
        if let Some(node) = run.reader
            && let Some(o) = ctx.lost_loan(flow, &BTreeSet::from([node]))
        {
            let who = format!("the exit of the `with` of `{}`", run.handler);
            self.report_ended_loan(ctx, (&who, None), o, span, None);
        }
    }

    /// R-OnAbort: an abort crossing the `with` of `handler` (`at` shows where, if an edge site
    /// does, and `crossing` why) runs its `finally`, whose effect is `fin` (at `fin_span`), as
    /// cleanup, which cannot unwind.
    fn finally_aborts(
        &mut self,
        handler: &str,
        (fin, fin_span): (&Eff, Span),
        mut notes: Vec<Note>,
        (at, crossing): (Option<Span>, Fact),
    ) {
        notes.extend(at.map(|span| Note {
            span,
            msg: "this may abort across it".into(),
            surface: None,
        }));
        self.err_blamed(
            Rule::OnAbort,
            fin.edge_site(ONLY_A).unwrap_or(fin_span),
            format!("an A edge escapes the `finally` of `{handler}`, which runs as cleanup when an abort crosses its `with`"),
            notes,
            vec![fin.aborts_why(|_| true), crossing],
        );
    }

    /// The type of a `with` of `handler` whose body has type `bty`, where a clause (at `at`)
    /// fixes the answer type, instantiated here as `t`: the body must have it (W-Type), and `!`
    /// or a fresh `queue()` takes it where it admits them.
    fn fixed_answer(&mut self, (t, at): (&Ty, Span), handler: &str, bty: &Ty, span: Span) -> Ty {
        if matches!(bty, Ty::Never | Ty::NewQueue)
            && let Some(j) = join_ty(bty, t)
        {
            return j;
        }
        if !has_error(t) && !has_error(bty) && !t.same(bty) {
            self.err_noted(
                Rule::Type,
                span,
                format!("expected `{t}`, the answer type of `{handler}`, found `{bty}`"),
                vec![Note {
                    span: at,
                    msg: format!("this clause of `{handler}` fixes the answer type"),
                    surface: None,
                }],
            );
        }
        bty.clone()
    }

    /// R-Bound at a `with` of `handler` whose body has type `bty` (R-Clause clause 11): its
    /// clauses see the body only through what they assume of it (`HandlerIface::assumed`), the
    /// answer bound's components of its type and the steps the resume envelope excludes of its
    /// effect past the `with` (`handled`), which their `resume` runs. Each fails where the body
    /// has what it excludes, by the fact a `with` instantiates its causes with (`iface_fact`,
    /// `answer` for the type's: `answer_lacks`); a body of type `!` has no value to lack one. A
    /// structured exit of the body past the `with` (`exits`) leaves a resumed body without
    /// returning to `resume`, as an abort past it does: it needs the envelope's A. The failure
    /// needs every step the body lacks; removing their causes removes it, so they alone are told.
    fn view_check(
        &mut self,
        iface: &InstSummary,
        handler: &str,
        (bty, answer, handled): (&Ty, &BTreeMap<IfaceStep, Fact>, &Eff),
        exits: Option<Span>,
        span: Span,
    ) {
        let hi = iface.handler.as_ref().expect("a handler's summary");
        let valued = *bty != Ty::Never && !has_error(bty);
        let (mut lacks, mut fact, mut notes) = (Vec::new(), Fact::new(), Vec::new());
        let mut lacked = Vec::new();
        for s in hi.assumed() {
            let has = match s.is_answer() {
                true if !valued => continue,
                _ => iface_fact(s, handled, answer),
            };
            if !has.is_empty() {
                lacks.push(self.lack_msg(s, bty));
                fact.extend(has);
                lacked.push(s);
            }
        }
        if let Some(at) = exits.filter(|_| !hi.resume.edges.a) {
            lacks.push("it may leave the `with` by `return`, `break` or `continue`".into());
            fact.extend(fixed());
            lacked.push(IfaceStep::ResumeWithout(ONLY_A));
            notes.push(Note {
                span: at,
                msg: "the body leaves the `with` here, skipping a clause's code after its `resume`"
                    .into(),
                surface: None,
            });
        }
        if lacks.is_empty() {
            return;
        }
        // What is asked of the answer is one thing, which each of its causes says a part of.
        let asks = |s: IfaceStep, l: IfaceStep| s.covers(l) || s.is_answer() && l.is_answer();
        let why = iface_why(&iface.why, |s| lacked.iter().any(|&l| asks(s, l)));
        notes.splice(0..0, iface_notes(&why, handler));
        let d = self.err_blamed(
            Rule::Bound,
            span,
            format!(
                "the body of this `with` does not satisfy what `{handler}`'s clauses assume of it, its answer bound and resume envelope: {}",
                lacks.join("; ")
            ),
            notes,
            vec![fact],
        );
        self.chain(d, why.iter().map(|&(_, c)| c));
    }

    /// How R-Bound at a `with` names step `s` that its body, of type `bty`, lacks. Wording
    /// only: which steps fail is `view_check`'s.
    fn lack_msg(&self, s: IfaceStep, bty: &Ty) -> String {
        use IfaceStep::*;
        match s {
            AnswerForget if self.destr(bty) != Destr::Linear => {
                format!("its type `{bty}` needs destruction")
            }
            AnswerDestruct | AnswerForget => format!("its type `{bty}` is linear"),
            AnswerCopy => format!("its type `{bty}` is not copy"),
            AnswerPortable => format!("its type `{bty}` is not portable"),
            AnswerQuiet => format!(
                "destroying a value of its type `{bty}` performs effects, or runs glue that may reach a scheduling point or move the task by itself"
            ),
            ResumeWithout(e) if e.s => "it may suspend past the `with`".into(),
            ResumeWithout(_) => "it may abort past the `with`".into(),
            ResumeNoMigrate | ResumePinned => "it may migrate the task".into(),
            ResumeTerminates => "it may diverge".into(),
        }
    }

    /// W-Root clause 6: the root installs a foreign effect's handler over its own capabilities,
    /// so each root signature meets the bound the clauses need of the parameter (R-Bound).
    pub(super) fn root_supplies(&mut self, h: &'p HandlerDecl, bounds: &[CapBound]) {
        for (p, b) in h.caps.iter().zip(bounds) {
            // A parameter the root does not supply is W-Root's (`check_foreign`).
            let Some(r) = prelude::root(&p.effect, &[]) else {
                continue;
            };
            let sig = self.root_bound(&p.effect, Vec::new(), r, prelude::HEAP);
            let misses = b.violations(sig.assumed(), true, None);
            if misses.is_empty() {
                continue;
            }
            let need: Vec<String> = misses.iter().map(|(n, _)| n.on(&p.name)).collect();
            let msg = format!(
                "the root supplies `{}` its own `{}`, and `{}`'s clauses need {}",
                h.name,
                p.effect,
                h.name,
                need.join(", ")
            );
            self.err(Rule::Bound, p.span, msg);
        }
    }

    /// The clauses and `finally` of `h` under `b`: Δ_inst as capability parameters, the
    /// instance's own capability at the body level, the answer type a clause fixes or else
    /// `R` of `b`'s kinds, and `resume` taking `b`'s envelope through an outer capability,
    /// besides the clauses' own outer edges.
    pub(super) fn check_handler_body(
        &mut self,
        h: &'p HandlerDecl,
        stat: &HandlerStatic,
        b: &UnitBounds,
    ) -> InstSummary {
        self.scope.rparam_ids.clear();
        let mut summary = optimistic(&self.idx, &[], b.caps.clone());
        let mut hi = HandlerIface {
            answer: Answer::Open(b.answer),
            resume: b.resume,
            facts: Default::default(),
        };
        let Some(effect) = self.idx.effect_decl(h.effect.as_str()) else {
            summary.handler = Some(hi);
            return summary;
        };
        self.scope.rparam_ids = self.region_param_ids(&h.tparams);
        let caps_with_sig = self.body_caps(&h.caps, &b.caps);
        let (mut ctx, mut flow) = self.new_ctx(caps_with_sig);
        let (cap_uids, _) = self.bind_cap_params(&mut ctx, &mut flow);
        // Each Δ_inst capability as if installed by its own `with` around this one, so every
        // edge names the parameter it goes to (the summary's levels; `with_facts`). A
        // canonical handler is installed only canonically, so its trait capabilities are
        // canonical installations (R-Canon clauses 5, 10).
        let nested = self.idx.nested_trait_caps(h);
        for (i, b) in ctx.scopes[0].bindings_mut().enumerate() {
            if let Binding::Cap(c) = b {
                c.level = Level::nth(i);
                c.canon_nested = nested.get(i).copied().unwrap_or(false);
            }
        }
        ctx.level = Level::nth(h.caps.len());
        for p in &h.fields {
            self.resolve_written(Some(&ctx), Site::code(&ctx), &p.ty, p.ty_span);
            let what = format!("field `{}` of handler `{}`", p.name, h.name);
            self.layout_not_stored(&p.ty, p.ty_span, &what);
        }
        let (names, inst): (Vec<String>, Vec<CapInfo>) = (ctx.scopes[0].iter())
            .filter_map(|(n, b)| match b {
                Binding::Cap(c) => Some((n.clone(), (**c).clone())),
                _ => None,
            })
            .unzip();
        let inst_caps: Vec<(&str, &CapInfo)> =
            names.iter().map(String::as_str).zip(&inst).collect();
        let cls = Clauses {
            inst_caps: &inst_caps,
            fields: self.state_fields(h).into(),
            par_denied: self.par_denied(h, stat, &inst_caps).into(),
            stat,
        };
        let my_level = ctx.level;
        let own_region = introduces_region(&self.idx, h).then(|| self.fresh_region(&ctx, "self"));
        let mut sig = self.handler_sig(h, effect, &[], &inst, own_region.as_ref(), b.resume);
        sig.portable_state &= h.fields.iter().all(|f| self.portable(&f.ty));
        let deps = inst.iter().filter_map(|c| c.node).collect();
        let owns = own_region.is_some();
        // The clauses are prechecked for the instance they belong to, before it exists.
        let uid = self.uid();
        let (mut pre, repeats) = self.clause_precheck(&ctx, h, &cls, &sig, uid);
        // A clause handing out more than its op declares is the handler's error.
        for (at, msg) in std::mem::take(&mut pre.excess) {
            self.err(Rule::HandOut, at, msg);
        }
        let own: Vec<(String, Ty)> = (TypeParam::types(&h.tparams))
            .map(|tp| (tp.name.clone(), Ty::Param(tp.name.clone())))
            .collect();
        sig.writes_behind |=
            self.state_reaches_params(h, &own) && self.writes_params(&own, &pre.puts);
        // `instance_cap` takes the writes, joining Δ_inst's into them, and the results; the
        // facts keep the clauses'.
        let (op_puts, results) = (
            std::mem::take(&mut pre.op_puts),
            std::sync::Arc::clone(&pre.results),
        );
        let info = self.instance_cap(
            &mut ctx,
            &mut flow,
            (h, "self", uid),
            &inst,
            sig,
            deps,
            owns,
            &mut pre,
        );
        let effs = pre.effs;
        let mut facts = WithFacts {
            holds_args: pre.holds,
            pins_args: pre.pins,
            aborts_args: pre.aborts,
            results,
            fin_moves: pre.fin_moves,
            puts: op_puts,
            cancel_nests: stat.cancel_nests,
            fin_fields: stat.fin_fields.clone(),
            fin_caps: stat.fin_caps.clone(),
            ..WithFacts::default()
        };
        // A `resume` takes the envelope's edges through capabilities outside the `with`: each
        // is a fact of the envelope, which inference narrows (R-Bound).
        let iface = |s: IfaceStep| Fact::from([Cause::Iface(s)]);
        let only = |a, s| iface(IfaceStep::ResumeWithout(Edges { a, s }));
        let mut base = Eff::default();
        if b.resume.diverges {
            base.may_diverge(iface(IfaceStep::ResumeTerminates));
        }
        if b.resume.edges.a {
            // The resumed body's aborts, of whatever kind they are: the `with` renames them.
            base.abort(OUTER, only(true, false), false);
        }
        if b.resume.edges.s {
            base.suspend(OUTER, only(false, true));
        }
        for e in effs.iter().flatten() {
            base.join(e.edges_to(|l| l < my_level));
        }
        // A clause that keeps what may not change threads across `resume` pins the token too:
        // entered from another thread, it would return on the `with`'s (R-ShareCap).
        let (mut resume_eff, mut clause_resume) = (base.clone(), base);
        if b.resume.migrates {
            resume_eff.migrate(iface(IfaceStep::ResumeNoMigrate));
            clause_resume.migrate(iface(IfaceStep::ResumePinned));
        }
        if let Some((t, at)) = self.clause_with_ty(&ctx, h, &cls, &info, &repeats) {
            hi.answer = Answer::Fixed(t, at);
        }
        let with_ty = hi.answer.ty();
        match &h.finally {
            Some(fb) => {
                let fin = self.check_finally(&ctx, h, fb, &info, &cls, &with_ty, &resume_eff);
                facts.fin = Some((fin.eff, fin.resumed, fin.puts));
                facts.fin_span = fb.span;
                facts.fin_marks = fin.state;
                summary.destroys.extend(fin.destroys);
                merge_stores(&mut summary.stores, fin.stores);
                meet_pools(&mut summary.destroy_pools, fin.pools);
                summary.within.extend(fin.within.then_some(None));
            }
            None => {
                let handler = &h.name;
                if let Some(f) = h.fields.iter().find(|f| self.is_linear(&f.ty)) {
                    self.err(
                        Rule::Linear,
                        f.span,
                        format!("linear handler state `{}: {}` of `{handler}` is not consumed: it has no `finally`", f.name, f.ty),
                    );
                }
                // Handler state dies with the `with`: only `finally` can destroy it.
                let owed =
                    (h.fields.iter()).find(|f| !self.is_linear(&f.ty) && self.must_destroy(&f.ty));
                if let Some(f) = owed {
                    self.err(
                        Rule::ExplicitDrop,
                        f.span,
                        format!("handler state `{}: {}` of `{handler}` needs destruction, and `{handler}` has no `finally` to destroy it", f.name, f.ty),
                    );
                }
            }
        }
        let ClausesCheck {
            mut esc,
            at_with,
            returned,
            resumed,
            state,
            destroys,
            within,
            stores,
            pools,
        } = self.check_clauses(&ctx, h, &cls, &with_ty, &clause_resume, &effs);
        summary.destroys.extend(destroys);
        summary.within.extend(within);
        merge_stores(&mut summary.stores, stores);
        meet_pools(&mut summary.destroy_pools, pools);
        facts.own = effs;
        facts.marks = state;
        facts.esc = at_with;
        facts.returned = returned;
        facts.resumed = resumed;
        esc.aborts.retain(|t| *t < my_level);
        // An abort a clause takes across the `with` runs `finally` as cleanup (R-OnAbort); one
        // the body takes is each `with`'s to check.
        if let Some((fin, _, _)) = &facts.fin
            && !fin.aborts.is_empty()
            && !esc.aborts.is_empty()
        {
            let crossing = (esc.edge_site(ONLY_A), esc.aborts_why(|_| true));
            self.finally_aborts(&h.name, (fin, facts.fin_span), Vec::new(), crossing);
        }
        facts.holds_frames = self.frame_holds.take().unwrap_or_default();
        facts.holds_aborts = self.abort_holds.take().unwrap_or_default();
        facts.beside_tasks = std::mem::take(&mut self.beside_tasks);
        hi.facts = std::sync::Arc::new(self.export_with_facts(
            facts,
            &inst,
            info.uid,
            own_region.as_ref(),
        ));
        self.unused_caps(super::unused::Owner::Handler(h), &cap_uids);
        self.scope.rparam_ids.clear();
        summary.handler = Some(hi);
        summary
    }

    /// What code given the capability of `with c = H[inst](..)` sees (core.md §1.2): the
    /// clauses' kinds (R-Conform), the clause row (Δ_inst's effects and their rows, `diverge`
    /// when a clause may diverge, and the ambient atoms a clause may perform), the region an
    /// allocator serves, and portability, which the clauses' resume envelope `resume` bounds too.
    pub(super) fn handler_sig(
        &mut self,
        h: &'p HandlerDecl,
        effect: &EffectDecl,
        sub: &[(String, Ty)],
        inst: &[CapInfo],
        own_region: Option<&RegionId>,
        resume: ResumeEnv,
    ) -> CapSig {
        let mut kinds = BTreeMap::new();
        let mut clauses = crate::fxhash::FxMap::default();
        for c in &h.clauses {
            clauses.entry(c.op.as_str()).or_insert(c);
        }
        for op in &effect.ops {
            match clauses.get(op.name.as_str()) {
                // The prelude's handlers of `Isa` answer its `level` with no clause (W-Root
                // clause 9): a constant of the instance, which no code could compute.
                None if crate::prelude::answers_isa_level(h, &op.name) => {
                    kinds.insert(op.name.clone(), op.kind);
                }
                None => self.err(
                    Rule::Conform,
                    h.span,
                    format!("`{}` has no clause for `{}`", h.name, op.name),
                ),
                Some(cl) => {
                    if !kind_conforms(op.kind, cl.kind) {
                        self.err(
                            Rule::Conform,
                            cl.span,
                            format!("`{}` is declared `{}`; a `{}` clause is more permissive or changes its outcome", op.name, op.kind, cl.kind),
                        );
                    }
                    kinds.insert(op.name.clone(), cl.kind);
                }
            }
        }
        let mut row: BTreeSet<Atom> = BTreeSet::new();
        for c in inst {
            row.insert(c.sig.atom());
            row.extend(c.sig.row.iter().cloned());
        }
        // What a clause may run with no capability, `diverge` included (R-NoAmbient).
        let reach = self.unit_reach(Unit::Handler(&h.name));
        row.extend(reach.ambient.iter().map(|a| Atom::row(a)));
        let role = self.idx.role(&h.effect);
        let region = if role.allocator() {
            match &h.attrs.region_from {
                Some(p) => (h.caps.iter().zip(inst))
                    .find(|(cp, _)| cp.name == *p)
                    .and_then(|(_, c)| c.sig.region.clone()),
                None => own_region.map(|r| r.name().to_string()),
            }
        } else if self.idx.carries_region(&h.effect) {
            let amb = self.scope.rparam_ids.get(AMBIENT);
            Some(amb.map_or_else(|| AMBIENT.to_string(), String::clone))
        } else {
            None
        };
        let args = self.handled_effect(h, sub);
        CapSig {
            exposure: self.op_exposure(&h.effect, &args),
            effect: h.effect.clone(),
            args,
            role,
            kinds,
            row,
            attrs: h.attrs.clone(),
            region,
            // Clauses run Δ_inst's tokens wherever the token goes (R-ShareCap). The caller
            // conjoins its fields', judged in the scope whose types they are.
            portable_state: inst.iter().all(|c| c.sig.portable_token()),
            // R-ShareCap clause 6: a handler with no fields has no state its clauses could see.
            stateless: h.stateless(),
            inst_shared: inst.iter().all(|c| c.sig.shared_portable()),
            // R-SharedState: by its declaration (`mut` fields, region handles).
            writes_state: declared_writes_state(&self.idx, h, sub),
            // Its own clauses' writes are its facts' (`check_with`, `check_handler_body`).
            writes_behind: inst.iter().any(|c| c.sig.writes_behind),
            pins_resume: resume.pinned,
            migrates: false,
            op_migration: None,
            sched: false,
            loan_sched: false,
        }
    }

    /// The instance of its effect `h` handles: its arguments' regions are the binders of `h`
    /// they name here (the instance's at a `with`), then its type parameters are `sub`'s,
    /// already resolved.
    pub(super) fn handled_effect(&self, h: &HandlerDecl, sub: &[(String, Ty)]) -> Vec<Ty> {
        let args = (h.effect_args.iter())
            .map(|(t, _)| self.resolve_regions_in(None, t).subst_ty(sub))
            .collect();
        self.effect_args(&h.effect, args)
    }

    /// Δ_inst capability `c`, supplied for `h`'s parameter `name`, as `h`'s clauses and
    /// `finally` see it: at the instance the parameter names, as they see `h`'s fields (its
    /// type parameters abstract, its regions `h`'s binders), whatever instance a `with` gives.
    fn inst_cap_seen(&self, h: &HandlerDecl, name: &str, c: &CapInfo) -> CapInfo {
        let mut c = c.clone();
        if let Some(p) = h.caps.iter().find(|p| p.name == name) {
            Rc::make_mut(&mut c.sig).args = (self.cap_param_args(p, &[]).iter())
                .map(|t| self.resolve_regions_in(None, t))
                .collect();
        }
        c
    }

    /// `h`'s fields as its clauses and `finally` see them: their regions are `h`'s binders (the
    /// instance's at a `with`), never a binder at the `with` spelled the same.
    fn state_fields(&self, h: &HandlerDecl) -> Vec<Param> {
        (h.fields.iter())
            .map(|p| Param {
                ty: self.resolve_regions_in(None, &p.ty),
                ..p.clone()
            })
            .collect()
    }
    /// What `h`'s declaration decides for its clauses and `finally` (`HandlerStatic`).
    pub(super) fn handler_static(&self, h: &HandlerDecl) -> HandlerStatic {
        HandlerStatic {
            cancel_nests: cancel_nests(&self.idx, h),
            fin_caps: finally_caps(h),
            fin_fields: (h.finally.as_ref().map(self_fields_named)).unwrap_or_default(),
            reentry: (h.clauses.iter())
                .flat_map(|c| self_fields_named(&c.body))
                .collect(),
            unshared: self.state_unshared(h).into(),
        }
    }

    /// R-SharedState: a plain write in `h`'s clauses or `finally` to a field `h` does not
    /// declare `mut` exceeds its declaration: an error in the handler. (`self` used whole is
    /// W-Type, and an unknown field W-Name, where the place is checked.)
    pub(super) fn undeclared_writes(&mut self, h: &HandlerDecl) {
        for (at, f) in plain_writes(h) {
            let Some(p) = f
                .as_deref()
                .and_then(|f| h.fields.iter().find(|p| p.name == f))
            else {
                continue;
            };
            if !p.mutable {
                let msg = format!(
                    "this writes `self.{}`, which `{}` does not declare `mut`: a handler's clauses and `finally` write only the fields it declares `mut`",
                    p.name, h.name
                );
                self.err(Rule::SharedState, at, msg);
            }
        }
    }

    /// R-Loan: at the entry of a clause or `finally` of an allocator with a region of its own,
    /// the instance holds a loan of each place its `bytes_storage` operands lend the region for
    /// its life (`lend_to_region`), so code there that ends one could replace those bytes under
    /// the allocations the region holds across clauses.
    fn lend_storage(&mut self, h: &HandlerDecl, ctx: &mut Ctx, flow: &mut Flow) {
        if !introduces_region(&self.idx, h) {
            return;
        }
        for (p, operands) in storage_lent(h) {
            self.lend_to_region(ctx, flow, p, &operands);
        }
    }

    /// Why an instance of `h` with Δ_inst `inst` has a non-portable token, may migrate the task,
    /// reach a scheduling point or diverge: what it does itself is `Fixed`, what Δ_inst does is
    /// Δ_inst's causes (R-Bound).
    fn sig_why(
        &mut self,
        h: &'p HandlerDecl,
        sig: &CapSig,
        inst: &[CapInfo],
        pre: &Precheck,
    ) -> SigWhy {
        let mut w = SigWhy::default();
        let excl = h.attrs.recv == Recv::Excl;
        let fields = !h.fields.iter().all(|f| self.portable(&f.ty));
        // R-ShareCap clause 1: an exclusive receiver keeps the token on one thread only where
        // its handler has state.
        if (excl && !sig.stateless) || fields {
            w.portable.insert(Cause::Fixed);
        }
        if excl || fields {
            w.unshared.insert(Cause::Fixed);
        }
        for c in inst.iter().filter(|c| !c.sig.shared_portable()) {
            let unportable = !c.sig.portable_token();
            let n = if unportable {
                BoundAttr::Portable
            } else {
                BoundAttr::Shared
            };
            let cause = c.cause(Narrowing::Attr(n));
            if unportable {
                w.portable.extend(cause.iter().cloned());
            }
            w.unshared.extend(cause);
        }
        // A Δ_inst capability's own bound may yet rule its writes out: `w.portable` names it.
        let bounded = (inst.iter()).any(|c| c.sig.writes_behind && !c.sig.portable_token());
        w.writes = (h.attrs.recv == Recv::Shared || sig.stateless)
            && (sig.writes_state || sig.writes_behind && !bounded || sig.pins_resume);
        if strict_moves(h) {
            w.migrates.insert(Cause::Fixed);
        }
        // A clause pinned across a migration point migrates by that point's causes.
        w.migrates.extend(pre.pinned.iter().cloned());
        for (cl, e) in h.clauses.iter().zip(&pre.effs) {
            let Some(e) = e else { continue };
            if moves_body(cl) {
                w.migrates.extend(e.strict_why());
            }
            w.sched.extend(e.sched_why());
        }
        w.migrates.extend(pre.fin_moves.iter().cloned());
        for c in inst.iter().filter(|c| c.sig.may_diverge()) {
            w.diverge
                .extend(c.cause(Narrowing::Attr(BoundAttr::Terminates)));
        }
        if self.unit_reach(Unit::Handler(&h.name)).diverges() {
            w.diverge.insert(Cause::Fixed);
        }
        w
    }

    /// Whether clauses writing `puts` (a handler's facts') write the storage behind a type
    /// parameter that `sub` fixes at a type reaching some (R-SharedState clause 9,
    /// `CapSig::writes_behind`).
    fn writes_params<'a>(
        &self,
        sub: &[(String, Ty)],
        puts: impl IntoIterator<Item = &'a Storage>,
    ) -> bool {
        (puts.into_iter())
            .any(|s| matches!(s, Storage::Param(t) if !self.param_storage(sub, t).is_empty()))
    }

    /// Why `h`'s clauses and `finally` may not run `par` (R-Par clause 2): its branches run the
    /// handler's code on several threads, its clauses through the tasks they resume, so the
    /// handler is `cross` and its own token portable (R-ShareCap clause 1): its state shared
    /// (`state_unshared`) and its Δ_inst's tokens portable. A pinned `resume` is no reason: a
    /// clause a task enters resumes on the branch that resumed the task.
    /// Each reason with its fact: Δ_inst's tokens are narrowed by `portable`, the rest fixed.
    fn par_denied(
        &self,
        h: &HandlerDecl,
        stat: &HandlerStatic,
        inst: &[(&str, &CapInfo)],
    ) -> Vec<(Reason, Fact)> {
        let mut out = Vec::new();
        if h.attrs.dispatch != Dispatch::Cross {
            let why = format!(
                "`par` is written only in a `cross` handler, and `{}` is not: its branches run its clauses on several threads (add `cross`)",
                h.name
            );
            out.push((Reason::bare(why), fixed()));
        }
        let runs = format!(
            "the branches of `par` run `{}`'s clauses and `finally` on several threads",
            h.name
        );
        for why in stat.unshared.iter() {
            let why = Reason {
                msg: format!("{runs}, and they share its state, {}", why.msg),
                notes: why.notes.clone(),
            };
            out.push((why, fixed()));
        }
        for (n, c) in inst.iter().filter(|(_, c)| !c.sig.portable_token()) {
            let why = format!(
                "{runs}, and they use `{n}`, a non-portable `{}` token",
                c.sig.key()
            );
            out.push((
                Reason::bare(why),
                c.cause(Narrowing::Attr(BoundAttr::Portable)),
            ));
        }
        out
    }

    /// Why `h`'s state may not be read on another thread while its clauses and `finally` run
    /// (R-Spawn, R-Par, R-SharedState): an exclusive receiver's code holds it and may write it
    /// meanwhile; a `shared` one's state is shared only if it is portable and written through
    /// synchronised cells alone (`declared_writes_state`).
    fn state_unshared(&self, h: &HandlerDecl) -> Vec<Reason> {
        if h.attrs.recv == Recv::Excl {
            let why = format!(
                "which `{}`, an exclusive receiver, holds and may write meanwhile",
                h.name
            );
            return vec![Reason::bare(why)];
        }
        let mut out: Vec<Reason> = (h.fields.iter().filter(|f| !self.portable(&f.ty)))
            .map(|f| {
                Reason::bare(format!(
                    "whose field `self.{}: {}` is not portable",
                    f.name, f.ty
                ))
            })
            .collect();
        if let Some(f) = mut_field(h) {
            out.push(Reason {
                msg: format!(
                    "which `{}` may write plainly (only through `Atomic`, `Mutex` or `Slots`)",
                    h.name
                ),
                notes: vec![mut_field_note(h, f)],
            });
        } else if declared_writes_state(&self.idx, h, &[]) {
            out.push(Reason::bare(format!(
                "which holds handles into region storage or a region owner, whose storage or allocator state `{}` may write (R-Spawn clause 12, R-Owner clause 12)",
                h.name
            )));
        }
        out
    }

    /// Handler-local code (a clause or `finally`) of `h`: Δ_inst and `own` bound at the
    /// instances `h` names (`inst_cap_seen`), the handler's state as the `self` pseudo-local and
    /// what its fields borrow as `*self`, and this handler's continuations its own
    /// (R-ContCapture, owners). An op result of a Δ_inst capability depends on `*self`, which
    /// stands for the instance's dependencies; one of `own` borrows `self`.
    fn handler_local_ctx(
        &mut self,
        h: &HandlerDecl,
        level: Level,
        clause: ClauseCtx,
        inst_caps: &[(&str, &CapInfo)],
        own: Option<(&str, &CapInfo)>,
        resume_eff: Eff,
    ) -> (Ctx, Flow) {
        let answer_ty = clause.with_ty.clone();
        let mut ctx = Ctx {
            level,
            clause: Some(Rc::new(clause)),
            resume_eff,
            resume_site: true,
            ..Ctx::default()
        };
        let mut flow = Flow::default();
        let s = self.declare_self_state(&mut ctx, &mut flow);
        let d = self.declare_self_deps(&mut ctx, &mut flow);
        self.receive_self(&mut ctx, &mut flow, &h.fields);
        // Per field that may carry (`may_carry`, through any number of borrows), the stand-in
        // for the backings its constructor argument brought: handler code sees its fields as a
        // callee sees its parameters, so a value read or borrowed out of the field depends on
        // it, and its marks are what the `with` instantiates (`StateMarks::owners`, R-Owner
        // clause 8).
        let mut backs = Vec::with_capacity(h.fields.len());
        for p in &h.fields {
            let node = self.idx.may_carry(&p.ty).then(|| {
                let (kind, roots) = (LocalKind::Referent, BTreeSet::new());
                ctx.declare_node(&mut flow, kind, "self", OUTER, true, roots)
            });
            backs.push(node);
        }
        ctx.self_backs = backs;
        let seen_as = |c: CapInfo, node: usize, state: usize| CapInfo {
            node: Some(node),
            state: Some(state),
            ..c
        };
        // Each Δ_inst instance is bound as the unit receives a capability (`bind_cap`), one
        // node per instance, so a loan of one is told apart from another (R-Loan); its instance
        // and state depend on `*self`, so what uses it does: an owner it backs may move to
        // another thread only with a portable token (R-Spawn, R-Migrate). That is a lifetime,
        // not storage: the instance reaches and writes nothing `*self` stands for (R-Loan
        // clause 27, `Ctx::delta_nodes`).
        let mut nodes: BTreeMap<usize, (usize, usize)> = BTreeMap::new();
        let mut scope: Vec<(String, Binding)> = Vec::new();
        for (n, c) in inst_caps {
            let (o, s) = match nodes.get(&c.uid) {
                Some(&os) => os,
                None => {
                    let os = self.bind_cap(&mut ctx, &mut flow, (n, &c.sig), Some(d));
                    nodes.insert(c.uid, os);
                    os
                }
            };
            let c = self.inst_cap_seen(h, n, c);
            scope.push((n.to_string(), Binding::Cap(Box::new(seen_as(c, o, s)))));
        }
        ctx.inst_nodes = nodes.values().map(|&(o, _)| o).collect();
        ctx.delta_nodes = ctx.inst_nodes.clone();
        ctx.inst_states = nodes.into_values().map(|(_, s)| s).collect();
        // The own capability's op results borrow `self`, or, as its clauses say, the state of a
        // Δ_inst instance (R-Loan); using it (a closure that performs on it, an instance given
        // it) depends on the instance, which outlives `finally`.
        if let Some((n, c)) = own {
            let (kind, deps) = (LocalKind::Instance, BTreeSet::from([d]));
            let o = ctx.declare_node(&mut flow, kind, n, OUTER, true, deps);
            ctx.outer_nodes.insert(o);
            let mut c = CapInfo {
                results: c.results.clone(),
                ..seen_as(c.clone(), o, s)
            };
            Rc::make_mut(&mut c.sig).args = self.handled_effect(h, &[]);
            scope.push((n.to_string(), Binding::Cap(Box::new(c))));
        }
        ctx.scopes.push(scope.into());
        // What a `resume`'s value borrows: storage outside the `with`, typed by the answer type
        // as a parameter's referent is by the parameter's.
        let (kind, roots) = (LocalKind::Referent, BTreeSet::new());
        let a = ctx.declare_node(&mut flow, kind, "resume", OUTER, true, roots);
        ctx.locals[a].set_ty(answer_ty);
        ctx.locals[a].whole = true;
        ctx.answer = Some(a);
        (ctx, flow)
    }

    /// `finally` runs after the body with `self` owned, and the handler's own capability bound
    /// to its `finally[c]` binder; it resumes stored continuations.
    #[allow(clippy::too_many_arguments)]
    fn check_finally(
        &mut self,
        ctx: &Ctx,
        h: &HandlerDecl,
        fb: &Block,
        info: &CapInfo,
        cls: &Clauses,
        with_ty: &Ty,
        resume_eff: &Eff,
    ) -> FinallyCheck {
        let my_level = info.level;
        let own = h.finally_cap.as_deref().map(|c| (c, info));
        let (mut inner, mut iflow) = self.handler_local_ctx(
            h,
            ctx.level.inner(),
            cls.finally_ctx(h, with_ty),
            cls.inst_caps,
            own,
            resume_eff.clone(),
        );
        inner.own_cap = Some(info.uid);
        inner.resume_ty = Some(with_ty.clone());
        inner.body_scope = inner.scopes.len();
        inner.reentry = cls.stat.reentry.clone();
        // A region owner field owns the instance's `_` (R-Home clause 15), as at construction.
        let ambient = self.ambient_id();
        let home = (cls.fields.iter())
            .find(|p| matches!(p.ty, Ty::Owner(..)))
            .filter(|_| !self.idx.role(&h.effect).allocator())
            .map(|p| (p.name.as_str(), ambient.as_str()));
        self.own_self_fields(&mut inner, &mut iflow, &cls.fields, false, home);
        self.lend_storage(h, &mut inner, &mut iflow);
        self.handed.push(Handed::default());
        let ExprInfo {
            ty: ft,
            eff: mut fe,
            origins: fo,
            ..
        } = self.check_block(&mut inner, &mut iflow, fb);
        let handed = self.handed.pop().expect("finally entry");
        // Nothing receives the value of `finally`: it is dropped where the block ends (or at `return`).
        let ret_vals = iflow
            .exits
            .remove(&(OUTER, false))
            .map(|(rf, vs)| {
                self.absorb(&mut inner, &mut iflow, rf, fb.span);
                vs
            })
            .unwrap_or_default();
        // What it stores behind the fields outlives it, on its end and each abort past it.
        let outer = inner.level.outer();
        let exits: Vec<(&Flow, Fact)> = std::iter::once((&iflow, fixed()))
            .chain((iflow.aborted.range(..outer)).map(|(_, f)| (f, held(&f.abort_why))))
            .collect();
        let who = format!("the `finally` of `{}`", h.name);
        self.leave_self(&inner, &exits, &who, &cls.fields);
        let within = inner.stores_within_self(&exits);
        let block_value = match &fb.tail {
            Some(t) => Point::At(t.id),
            None => Point::End(fb.id),
        };
        let mut drop_tys = vec![(ft, fo, (Some(block_value), fb.span))];
        drop_tys.extend(
            (ret_vals.into_iter()).map(|v| (v.ty, v.origins, (v.at.map(Point::At), v.val_span))),
        );
        for (dt, origins, (point, at)) in drop_tys {
            // An owner it holds is released where `finally` ends.
            let what = Released::Value(format!("the value of the `finally` of `{}`", h.name));
            let dropped = (&dt, &origins);
            fe.join(self.release_value(&mut inner, &mut iflow, dropped, what, (point, at)));
            let dropped = vec![answer_cause(&dt, IfaceStep::AnswerForget)];
            if self.is_linear(&dt) {
                self.err_blamed(
                    Rule::Linear,
                    at,
                    format!(
                        "the value of the `finally` of `{}`, of linear type `{dt}`, is never consumed",
                        h.name
                    ),
                    Vec::new(),
                    dropped,
                );
            } else if self.must_destroy(&dt) {
                self.err_blamed(
                    Rule::ExplicitDrop,
                    at,
                    format!("the value of the `finally` of `{}`, of type `{dt}`, is dropped without `destroy`", h.name),
                    Vec::new(),
                    dropped,
                );
            }
        }
        // Nothing runs after `finally`: every field that needs destruction is its to consume.
        for (f, t) in self.unconsumed_fields(&inner, &iflow) {
            let (rule, what) = if self.is_linear(&t) {
                (Rule::Linear, "linear")
            } else {
                (Rule::ExplicitDrop, "needs-drop")
            };
            self.err(
                rule,
                fb.span,
                format!("{what} handler state `{f}: {t}` of `{}` is not consumed by its `finally` on every path", h.name),
            );
        }
        // The delimiter is gone: an A or S edge to the own capability has no target.
        if fe.aborts.contains(&my_level) || fe.susp.contains(&my_level) {
            let c = h.finally_cap.as_deref().unwrap_or("self");
            self.err(
                Rule::Conform,
                fe.level_site(my_level).unwrap_or(fb.span),
                format!("`finally` of `{}` runs after `{c}`'s delimiter is gone; an A or S edge to `{c}` escapes this tail context", h.name),
            );
        }
        let fin_eff = fe.without_level(my_level);
        FinallyCheck {
            eff: fin_eff,
            resumed_with: handed.other,
            state: inner.state_marks(),
            resumed: inner.resumed.map(|e| e.intersect(NO_ABORT)),
            puts: self.unit_puts(&inner),
            // A raw store hands the value to storage that destroys it (R-Canon clause 11).
            destroys: (inner.destroyed_tparams.into_iter())
                .chain(inner.stored_tparams.keys().cloned())
                .collect(),
            stores: inner.stored_tparams,
            pools: inner.destroy_pools.into_inner(),
            within,
        }
    }

    /// Checks every clause at this `with` (`ClausesCheck`). `own` is each clause's effect
    /// without what a body it resumes does (`clause_precheck`).
    fn check_clauses(
        &mut self,
        ctx: &Ctx,
        h: &HandlerDecl,
        cls: &Clauses,
        with_ty: &Ty,
        resume_eff: &Eff,
        own: &[Option<Eff>],
    ) -> ClausesCheck {
        let mut out = ClausesCheck {
            esc: Eff::default(),
            at_with: Eff::default(),
            returned: OpResult::default(),
            resumed: None,
            state: StateMarks::default(),
            destroys: BTreeSet::new(),
            within: BTreeSet::new(),
            stores: BTreeMap::new(),
            pools: BTreeMap::new(),
        };
        let args = self.handled_effect(h, &[]);
        for (cl, own) in h.clauses.iter().zip(own) {
            let Some(op) = self.op_subst(&h.effect, &args, &cl.op) else {
                continue;
            };
            let own = own.as_ref();
            let c = self.check_clause(ctx, h, cl, &op, cls, with_ty, resume_eff, own);
            if let Some(admitted) = c.resumed {
                out.resumed = Some(out.resumed.map_or(admitted, |e| e.intersect(admitted)));
            }
            if returns_to_with(cl.kind) {
                out.returned.join(c.out.result);
            }
            out.returned.join(c.out.handed.abort);
            let mut at_with = c.eff.clone();
            if !returns_to_with(cl.kind) && !writes_resume(&cl.body) {
                at_with.aborts = Default::default();
            }
            out.at_with.join(at_with);
            out.esc.join(c.eff);
            out.state.join(&c.state);
            out.destroys.extend(c.destroys);
            let of = |i| (cl.op.clone(), i);
            (out.within).extend(c.within.into_iter().map(|i| i.map(of)));
            merge_stores(&mut out.stores, c.stores);
            meet_pools(&mut out.pools, c.pools);
        }
        out
    }

    /// The capability `uid` of an instance of `h` bound to `cap` with signature `sig`, its
    /// instance node depending on `deps` and its state, from what its clauses tell (`pre`,
    /// whose results and writes it takes).
    #[allow(clippy::too_many_arguments)]
    fn instance_cap(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (h, cap, uid): (&'p HandlerDecl, &str, usize),
        inst: &[CapInfo],
        sig: CapSig,
        deps: BTreeSet<usize>,
        owns_region: bool,
        pre: &mut Precheck,
    ) -> CapInfo {
        let sig = self.instance_sig(h, inst, sig, pre);
        let own_loan = pre.sched && h.attrs.recv == Recv::Excl;
        let node = ctx.declare_node(flow, LocalKind::Instance, cap, ctx.level, true, deps);
        // An instance introducing a region binds it, as an owner local does (R-Escape clause 5).
        if owns_region {
            ctx.set_region(node, sig.region.as_deref().map(RegionId::named));
        }
        let state = BTreeSet::from([node]);
        let state = ctx.declare_node(flow, LocalKind::State, cap, ctx.level, true, state);
        let why = self.sig_why(h, &sig, inst, pre);
        let mut info = CapInfo::new(sig, ctx.level, uid);
        info.why = Some(Rc::new(why));
        info.handler = Some(h.name.as_str().into());
        info.node = Some(node);
        info.state = Some(state);
        info.owns_region = owns_region;
        // A forwarder's tasks run under the executor it forwards to (R-Held clauses 1, 8).
        info.forwards = (forward_targets(&self.idx, h).into_iter())
            .filter_map(|j| inst.get(j))
            .map(|c| c.uid)
            .collect();
        info.results = Some(std::mem::take(&mut pre.results));
        let mut loan_reach: BTreeMap<usize, Fact> = BTreeMap::new();
        let receiver = own_loan.then(|| (info.uid, loan_quiet(info.uid)));
        for (z, f) in receiver.into_iter().chain(inst_loans(pre.sched, inst)) {
            loan_reach.entry(z).or_default().extend(f);
        }
        info.loan_reach = Rc::new(loan_reach);
        // Its clauses may run Δ_inst's, and theirs: entering it enters them, and a loan of its
        // state may be a loan of theirs, whose op results it may hand out (R-Loan clause 3).
        info.reach = Rc::new(inst.iter().flat_map(CapInfo::reached).collect());
        // Entering it runs its clauses, which may enter its Δ_inst's (R-Spawn).
        let mut puts = std::mem::take(&mut pre.puts);
        let given = |s: &Storage| inst.iter().any(|c| c.puts.contains(s));
        info.own_puts = Rc::new(puts.iter().filter(|s| !given(s)).cloned().collect());
        puts.extend(inst.iter().flat_map(|c| c.puts.iter().cloned()));
        info.puts = Rc::new(puts);
        // What a clause run on its perform site aborts with through what the instance was given
        // starts wherever its op runs (R-Conform clause 3; `site_eff` adds what Δ_inst's own
        // inline clauses escape with).
        let escapes: Escapes = (h.clauses.iter().zip(&pre.effs))
            .filter(|(cl, _)| !returns_to_with(cl.kind))
            .filter_map(|(cl, e)| {
                let e = e.as_ref()?;
                let outer = (e.aborts.iter()).filter(|&&l| l < ctx.level);
                let v: Vec<(Level, Fact, bool)> = outer
                    .map(|&l| (l, e.aborts_why(|x| x == l), e.raises.contains(&l)))
                    .collect();
                (!v.is_empty()).then(|| (cl.op.clone(), v))
            })
            .collect();
        info.escapes = Rc::new(escapes);
        info
    }

    /// The signature `sig` of an instance of `h` with Δ_inst `inst`, completed by what its
    /// clauses tell (`pre`): whether it may migrate the task, reach a scheduling point or leave
    /// a clause holding its loan at one (R-Migrate, R-Loan), and which ops' clauses hold or pin
    /// their arguments.
    pub(super) fn instance_sig(
        &self,
        h: &HandlerDecl,
        inst: &[CapInfo],
        mut sig: CapSig,
        pre: &Precheck,
    ) -> CapSig {
        let migration = OpMigration {
            holds_args: pre.holds.keys().cloned().collect(),
            pins_args: pre.pins.keys().cloned().collect(),
            aborts_args: pre.aborts.keys().cloned().collect(),
        };
        sig.op_migration = (migration != OpMigration::default()).then(|| Box::new(migration));
        sig.migrates = strict_moves(h) || pre.migrates;
        sig.sched = pre.sched;
        let own_loan = pre.sched && h.attrs.recv == Recv::Excl;
        sig.loan_sched = own_loan || inst_loans(pre.sched, inst).next().is_some();
        sig
    }

    /// What `op`'s result, and a store its clause makes through an `&mut` parameter, may
    /// borrow, read from declarations alone (R-HandOut clause 4), of the handler `p` says. Any
    /// handler's: a result that can hold a borrow may borrow what the fields borrow and the
    /// perform site's frame, and, with no declared origins, the instance's state and a Δ_inst
    /// state; declared origins (`-> &{x, …} T`) name the parameters it borrows and `self`, the
    /// instance's own state. A store through a writable parameter may hold what the fields borrow
    /// or a Δ_inst state, never the state (R-HandOut clause 6), and another argument only where
    /// that one is declared `keep`. A trait op whose declared result writes no borrow hands out
    /// neither the frame nor the state (`unlent_result`).
    pub(super) fn declared_result(&self, p: OpProvider, effect: &str, op: &OpDecl) -> OpResult {
        if let OpProvider::Known(m) = p {
            return m.get(&op.name).copied().unwrap_or_default();
        }
        let ret = self.idx.carries_borrow(&op.ret);
        let stores = op.params.iter().any(|p| self.writes_through(&p.ty));
        let (state, inst) = match op.ret.declared_origins() {
            Some(d) => (d.iter().any(|p| p.path[0] == "self"), false),
            None => (ret, ret),
        };
        let lent = !self.unlent_result(effect, &op.name);
        let mut r = OpResult {
            state: state && lent,
            deps: ret || stores,
            frame: lent
                && (ret || stores)
                && op.params.iter().any(|p| self.idx.carries_borrow(&p.ty)),
            inst: inst || stores,
            args: stores && op.params.iter().any(|p| p.keep),
        };
        match p {
            OpProvider::Known(_) | OpProvider::Any(None) => {}
            // An unknown handler of a trait effect has a Δ_inst op that lends only where its
            // bound's clause row names an effect whose ops may lend (R-HandOut clause 4); Kernel
            // W has no trait effect.
            OpProvider::Any(Some(row)) => r.inst &= self.row_lends(row),
            OpProvider::Handler { h, lends, has_inst } => {
                r.state &= self.state_lends(h, &op.ret);
                // What the instance depends on: what its fields borrow and its Δ_inst instances,
                // which a value the clause builds may hold without an op result lending: an
                // owner or `Slots` table backed by a Δ_inst `Alloc` (R-Owner clause 5; a `dyn`
                // box captures none, R-Dyn clause 3). Storage a Δ_inst `Alloc` allocated lies in
                // the region it serves, which the result's type names: at a `with`, as the
                // capability fixes it (R-Home); a canonical handler names none it serves
                // (R-Canon). A borrow comes from elsewhere.
                let builds = has_inst && self.idx.carry(&op.ret).owned;
                // A trait effect's op without declared origins lends only what its
                // borrow-carrying parameters reach and, where Δ_inst lends, the Δ_inst states
                // (R-HandOut clause 7): what a caller not knowing the handler assumes.
                let elided =
                    self.idx.is_trait_effect(effect) && op.ret.declared_origins().is_none();
                let fields_borrow =
                    !elided && h.fields.iter().any(|f| self.idx.carries_borrow(&f.ty));
                r.state &= !elided;
                r.deps &= lends || builds || fields_borrow;
                r.inst &= lends;
            }
        }
        r
    }

    /// Whether a clause may store a borrow through a parameter of type `ty`: storage behind
    /// `&` is read-only (W-Type clause 15) but for a `Mutex` payload or a handle's target
    /// (`has_mut_borrow`), so only through an `&mut` it reaches by value or such a payload,
    /// and not through an `&mut T` whose `T` holds no borrow (`resize`'s `&mut Mem[_]`).
    pub(super) fn writes_through(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Borrow(Mutability::Mut, t, _) if !self.idx.carries_borrow(t) => false,
            _ => self.has_mut_borrow(ty),
        }
    }

    /// Whether no op of capability `c` lends a state: of a trait whose ops' results name no `self`
    /// and whose row has no effect that lends, whose state this one's node stands for too (R-HandOut
    /// clause 5). Here it stands for what the ops reveal alone.
    pub(super) fn lends_no_state(&self, c: &CapInfo) -> bool {
        let names_self = |o: &OpDecl| {
            (o.ret.declared_origins()).is_some_and(|d| d.iter().any(|p| p.path[0] == "self"))
        };
        self.idx.is_trait_effect(&c.sig.effect)
            && !self.row_lends(&c.sig.row)
            && (self.idx.effect_decl(&c.sig.effect)).is_some_and(|e| !e.ops.iter().any(names_self))
    }

    /// Whether an op of `effect` at `args` may hand out a borrow of any handler's instance.
    pub(super) fn effect_lends(&self, effect: &str, args: &[Ty]) -> bool {
        (self.idx.effect_decl(effect)).is_some_and(|e| {
            (e.ops.iter())
                .filter_map(|o| self.op_subst(effect, args, &o.name))
                .any(|o| {
                    let r = self.declared_result(OpProvider::Any(None), effect, &o);
                    r.state || r.deps || r.inst
                })
        })
    }

    /// Whether trait `effect` is stateless (R-Canon clause 10): no effect of its row lends or
    /// serves a region, so its canonical handlers hold only nested capabilities of stateless traits.
    pub(super) fn stateless(&self, effect: &str) -> bool {
        (self.idx.trait_row(effect).iter())
            .all(|x| !self.idx.carries_region(x) && !self.effect_lends(x, &[]))
    }

    /// Whether a nested capability of trait `effect` makes no handle (R-Canon clause 10): no
    /// effect of its row lends, and only an allocator serves a region, making fresh storage or
    /// reclaiming what it is handed.
    pub(super) fn makes_no_handle(&self, effect: &str) -> bool {
        (self.idx.trait_row(effect).iter()).all(|x| {
            (!self.idx.carries_region(x) || self.idx.role(x).allocator())
                && !self.effect_lends(x, &[])
        })
    }

    /// R-HandOut clause 7: whether `op` of trait effect `effect` declares a result that lends
    /// nothing of the perform site's frame or of the handler's state, whatever `Self` fixes: its
    /// declared type holds no borrow but through the effect's type parameters, which `Self`
    /// determines (R-Canon clause 1), so an iterator's item borrows what the iterator holds,
    /// never the iterator. A result type that writes one (`-> &T`, `Option<&{self} T>`) lends.
    pub(super) fn unlent_result(&self, effect: &str, op: &str) -> bool {
        self.unlent_params(effect, op).is_some()
    }

    /// Where `op`'s result is unlent (`unlent_result`), per parameter whether its declared type
    /// is a borrow (`__self: &mut Self_`), whose referent the result does not borrow, as opposed
    /// to a value (`x: T`), whose borrows it may hold whatever the effect's arguments are.
    pub(super) fn unlent_params(&self, effect: &str, op: &str) -> Option<Vec<bool>> {
        if !self.idx.is_trait_effect(effect) {
            return None;
        }
        let e = self.idx.effect_decl(effect)?;
        let o = self.idx.op(effect, op)?;
        let borrows = o.params.iter().map(|p| matches!(p.ty, Ty::Borrow(..)));
        self.idx.unlent_op(e, o).then(|| borrows.collect())
    }

    /// R-HandOut clause 7: whether every parameter of `op` holds what it holds through shared
    /// borrows only, past its own borrow: no `&mut` and no interior-mutable storage
    /// (`has_mut_borrow`), so what an unlent result reads out of a referent stays as it is while
    /// the perform site's loans of it live, and no later perform writes through a borrow it holds
    /// (an `&mut` held there is decision 4412's lending case).
    fn holds_shared_only(&self, op: &OpDecl) -> bool {
        (op.params.iter()).all(|p| match &p.ty {
            Ty::Borrow(_, t, _) => !self.has_mut_borrow(t),
            t => !self.has_mut_borrow(t),
        })
    }

    /// R-HandOut clause 7 at a clause of `h`: where `op`'s result is unlent and names a borrow
    /// only through `h`'s type parameters, a value it hands out is one the clause was given or
    /// read out of storage, never a borrow of the frame or the state it made itself, whose type
    /// would be a borrow type of its own (parametricity).
    fn parametric_result(&self, h: &HandlerDecl, op: &OpDecl) -> bool {
        let plain: Vec<(&str, Ty)> = (TypeParam::types(&h.tparams))
            .map(|p| (p.name.as_str(), Ty::Unit))
            .collect();
        self.unlent_result(&h.effect, &op.name)
            && !self.idx.carries_borrow(&op.ret.subst_ty(&plain))
    }

    /// Whether a handler whose clause row is `row` may have a Δ_inst op that hands out a
    /// borrow of its instance: a wildcard admits any effect.
    fn row_lends(&self, row: &BTreeSet<Atom>) -> bool {
        row.iter().any(|a| match a {
            Atom::Rest { .. } => true,
            Atom::Ground(_) => false,
            Atom::Named(e) => {
                let name = e.effect();
                self.effect_lends(name, &self.effect_args(name, Vec::new()))
            }
        })
    }

    /// Whether a value of `ret` may borrow `h`'s state: some borrow it may hold points at a
    /// type that some field holds as a place of the state, not behind a borrow (a borrow field's
    /// referent is what the fields borrow). A type parameter or answer type matches any type.
    fn state_lends(&self, h: &HandlerDecl, ret: &Ty) -> bool {
        self.fields_lend(h.fields.iter(), ret)
    }

    /// Whether handler field `p` is unwritten state, which R-HandOut clause 8 lets a borrow of
    /// leave its clause: not declared `mut`, and of a type plain through shared borrows that
    /// reaches no `&mut` at any depth (`Index::plain_without_mut`). Plain rules out a `Mutex`
    /// payload, a handle's target, raw storage, an `Atomic` of a `Ptr`, code, a type parameter
    /// and an unknown type (decision 12629's walk; an `Atomic` of an integer or `Bool` is
    /// plain); an `&mut` field not declared `mut` is still written through by whatever it is
    /// handed (`reb(self.k)`, `self.k.set(9)`), the clause's own calls included. Both of clause
    /// 8's gates read this one predicate.
    fn unwritten_field(&self, p: &Param) -> bool {
        !p.mutable && self.idx.plain_without_mut(&p.ty)
    }

    /// Whether a value of `ret` may borrow state some code may write while it lives, which
    /// R-HandOut clause 8 keeps in its clause: a place of a field that is not unwritten
    /// (`unwritten_field`). An unwritten one is read-only for every clause and `finally` while
    /// the `with` body runs, so a borrow of it may leave.
    pub(super) fn state_lends_written(&self, fields: &[Param], ret: &Ty) -> bool {
        let written = (fields.iter()).filter(|f| !self.unwritten_field(f));
        self.fields_lend(written, ret)
    }

    /// R-HandOut clause 8 by place: a value whose type may lend a written field leaves its
    /// clause borrowing the state only if every loan of the state it reaches, and every loan
    /// such a loan refines, names as its first step an unwritten field (`unwritten_field`), and
    /// it reaches one. A state reached through no loan, or through a loan whose place starts
    /// elsewhere (a dereference, an unknown step), keeps it.
    pub(super) fn lends_unwritten_only(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        fields: &[Param],
        origins: &BTreeSet<usize>,
    ) -> bool {
        let Some(s) = ctx.self_state else {
            return true;
        };
        let mut todo: Vec<usize> = flow.reach(origins).into_iter().collect();
        let mut seen = BTreeSet::new();
        let mut named = false;
        while let Some(o) = todo.pop() {
            let o = ctx.ended_loan(o).unwrap_or(o);
            if !seen.insert(o) {
                continue;
            }
            let Some(l) = ctx.nodes.loans.get(&o) else {
                continue;
            };
            todo.extend(l.via.iter().copied());
            if !l.base.contains(&s) {
                continue;
            }
            let exempt =
                |f: &str| (fields.iter()).any(|p| *p.name == *f && self.unwritten_field(p));
            match l.path.first() {
                Some(super::path::Step::Field(f)) if exempt(f) => named = true,
                _ => return false,
            }
        }
        named
    }

    /// `state_lends` over the fields `fields`.
    fn fields_lend<'f>(&self, fields: impl Iterator<Item = &'f Param> + Clone, ret: &Ty) -> bool {
        let mut targets = Vec::new();
        if !self.borrow_targets(ret, &mut targets, &mut BTreeSet::new()) {
            return fields.clone().next().is_some();
        }
        let mut places = Vec::new();
        let mut seen = BTreeSet::new();
        for f in fields {
            if !self.state_places(&f.ty, &mut places, &mut seen) {
                return !targets.is_empty();
            }
        }
        (targets.iter()).any(|t| places.iter().any(|p| same_shape(t, p)))
    }

    /// The types that the borrows `ty` writes point at, only the `&mut`s where `muts`, into
    /// `out`; what a type parameter of it stands for is not written.
    pub(super) fn written_borrows(
        &self,
        ty: &Ty,
        muts: bool,
        out: &mut Vec<Ty>,
        seen: &mut BTreeSet<String>,
    ) {
        match ty {
            Ty::Borrow(m, t, _) => {
                if !muts || *m == Mutability::Mut {
                    out.push((**t).clone());
                    self.written_borrows(t, muts, out, seen);
                }
            }
            Ty::Named(..) => (self.named_parts(ty, seen).iter())
                .for_each(|t| self.written_borrows(t, muts, out, seen)),
            _ => (ty.children()).for_each(|t| self.written_borrows(t, muts, out, seen)),
        }
    }

    /// The types the borrows a value of `ty` may hold point at, into `out`; `false` when one
    /// may point at anything (a type parameter, a callback's captures).
    fn borrow_targets(&self, ty: &Ty, out: &mut Vec<Ty>, seen: &mut BTreeSet<String>) -> bool {
        match ty {
            Ty::Borrow(_, t, _) => {
                out.push((**t).clone());
                self.borrow_targets(t, out, seen)
            }
            Ty::Param(_) | Ty::Answer(_) | Ty::Error | Ty::Fn(_) | Ty::Slots(..) | Ty::NewSlots => {
                false
            }
            Ty::Boxed(_, t)
            | Ty::RRef(_, t)
            | Ty::Ptr(_, t)
            | Ty::Slice(t)
            | Ty::Gen(_, t)
            | Ty::Rc(_, _, t)
            | Ty::Mutex(t)
            | Ty::Atomic(t)
            | Ty::Array(_, t)
            | Ty::Cont(t, _)
            | Ty::Queue(t, _) => self.borrow_targets(t, out, seen),
            Ty::Named(..) => self
                .named_parts(ty, seen)
                .iter()
                .all(|t| self.borrow_targets(t, out, seen)),
            Ty::Unit
            | Ty::Int
            | Ty::Bool
            | Ty::Char
            | Ty::Str
            | Ty::Never
            | Ty::Waker
            | Ty::Fixed(_)
            | Ty::Float(_)
            | Ty::Simd(..)
            | Ty::Mask(..)
            | Ty::NewQueue
            | Ty::Fd
            | Ty::Group
            | Ty::Mem(_)
            | Ty::Owner(..)
            | Ty::Dyn(..) => true,
        }
    }

    /// The types of the places of a value of `ty` that are its own storage, `ty` included, into
    /// `out`: through fields, payloads and owning pointers, and through `&mut`s, whose reborrows
    /// borrow the state holding them (R-HandOut clause 4, design decision 84), never behind a
    /// shared borrow. `false` when one may be of any type (a type parameter).
    fn state_places(&self, ty: &Ty, out: &mut Vec<Ty>, seen: &mut BTreeSet<String>) -> bool {
        out.push(ty.clone());
        match ty {
            Ty::Param(_) | Ty::Answer(_) | Ty::Error => false,
            Ty::Boxed(_, t)
            | Ty::RRef(_, t)
            | Ty::Ptr(_, t)
            | Ty::Slice(t)
            | Ty::Gen(_, t)
            | Ty::Rc(_, _, t)
            | Ty::Mutex(t)
            | Ty::Atomic(t)
            | Ty::Borrow(Mutability::Mut, t, _)
            | Ty::Array(_, t) => self.state_places(t, out, seen),
            Ty::Named(..) => self
                .named_parts(ty, seen)
                .iter()
                .all(|t| self.state_places(t, out, seen)),
            Ty::Unit
            | Ty::Int
            | Ty::Bool
            | Ty::Char
            | Ty::Str
            | Ty::Never
            | Ty::Waker
            | Ty::Fixed(_)
            | Ty::Float(_)
            | Ty::Simd(..)
            | Ty::Mask(..)
            | Ty::NewQueue
            | Ty::NewSlots
            | Ty::Fd
            | Ty::Group
            | Ty::Borrow(..)
            | Ty::Mem(_)
            | Ty::Cont(..)
            | Ty::Queue(..)
            | Ty::Slots(..)
            | Ty::Owner(..)
            | Ty::Fn(_)
            | Ty::Dyn(..) => true,
        }
    }

    /// The field and payload types of struct or enum type `ty`, its arguments substituted;
    /// none once `seen` holds it (a recursive type's parts are already walked).
    fn named_parts(&self, ty: &Ty, seen: &mut BTreeSet<String>) -> Vec<Ty> {
        let Ty::Named(n, _, args) = ty else {
            return Vec::new();
        };
        if !seen.insert(self.idx.once(ty).to_string()) {
            return Vec::new();
        }
        self.idx.fields_at(n, args).unwrap_or_default()
    }

    /// Before the body, checked silently: what the clauses of instance `uid` tell it
    /// (`Precheck`), and per clause whether `clause_with_ty` may stand in for its own silent
    /// check of it (`Repeat`).
    fn clause_precheck(
        &mut self,
        ctx: &Ctx,
        h: &'p HandlerDecl,
        cls: &Clauses,
        sig: &CapSig,
        uid: usize,
    ) -> (Precheck, Vec<Option<Repeat<'p>>>) {
        let args = self.handled_effect(h, &[]);
        let ops: Vec<Option<OpDecl>> = (h.clauses.iter())
            .map(|cl| self.op_subst(&h.effect, &args, &cl.op))
            .collect();
        let none = Eff::default();
        // A continuation taken from handler state may be any suspending op's.
        let mut other = OpResult::default();
        let mut puts = BTreeSet::new();
        let mut op_puts: BTreeMap<String, BTreeSet<Storage>> = BTreeMap::new();
        let mut repeats = Vec::with_capacity(h.clauses.len());
        self.mute += 1;
        let muted: Vec<Option<ClauseCheck>> = (h.clauses.iter().zip(&ops))
            .map(|(cl, op)| {
                let op = op.as_ref()?;
                let skippable = fixes_no_answer(cl) && self.trial.is_none();
                let mark = skippable.then(|| self.quiet_mark());
                let c = self.check_clause(ctx, h, cl, op, cls, &Ty::Error, &none, None);
                repeats.push(mark.and_then(|m| self.repeat_since(m)));
                other.join(c.out.handed.other);
                puts.extend(c.puts.iter().cloned());
                (op_puts.entry(cl.op.clone()).or_default()).extend(c.puts.iter().cloned());
                Some(c)
            })
            .collect();
        let resumes_borrow = (h.clauses.iter().zip(&ops)).any(|(cl, op)| {
            cl.kind.suspends() && op.as_ref().is_some_and(|o| self.idx.carries_borrow(&o.ret))
        });
        // `finally` resumes the continuations the body parked on the thread it runs on: one
        // that may move the task runs over the body as a migrating clause does (R-Migrate).
        let mut fin_moves = Fact::new();
        if let Some(fb) = (h.finally.as_ref()).filter(|fb| writes_resume(fb)) {
            let info = CapInfo::new(sig.clone(), ctx.level, uid);
            let never = Ty::Error;
            let fin = self.check_finally(ctx, h, fb, &info, cls, &never, &none);
            if resumes_borrow {
                other.join(fin.resumed_with);
            }
            if fin.eff.migrates() {
                fin_moves = fin.eff.strict_why();
            }
        }
        self.mute -= 1;
        let mut results = BTreeMap::new();
        let mut migrates = !fin_moves.is_empty();
        let mut sched = false;
        let (mut holds, mut pins) = (BTreeMap::new(), BTreeMap::new());
        let mut aborts = BTreeMap::new();
        let mut excess = Vec::new();
        for ((cl, op), c) in h.clauses.iter().zip(&ops).zip(&muted) {
            let (Some(op), Some(c)) = (op, c) else {
                continue;
            };
            let ret_borrows = self.idx.carries_borrow(&op.ret);
            let hands_back = ret_borrows || op.params.iter().any(|p| self.has_mut_borrow(&p.ty));
            let over = moves_body(cl);
            sched |= c.eff.sched;
            migrates |= over && c.eff.migrates();
            if !c.holds_frame.is_empty() {
                holds.insert(cl.op.clone(), c.holds_frame.clone());
            }
            if !c.aborts_args.is_empty() {
                aborts.insert(cl.op.clone(), c.aborts_args.clone());
            }
            if !c.pins_args.is_empty() {
                pins.insert(cl.op.clone(), c.pins_args.clone());
            }
            if !hands_back {
                continue;
            }
            // What the clause hands out is read from the declaration (R-Loan clause 3); what
            // its body does is within it, `keep` checked where it stores (`clause_escape`).
            let inst = cls.inst_caps;
            let lends = inst
                .iter()
                .any(|(_, c)| self.effect_lends(&c.sig.effect, &c.sig.args));
            let has_inst = !inst.is_empty();
            let declared =
                self.declared_result(OpProvider::Handler { h, lends, has_inst }, &h.effect, op);
            let mut r = c.out.stores;
            match cl.kind {
                Kind::Tail | Kind::Fallible => r.join(c.out.result),
                // The result is the value the continuation is resumed with, here or wherever
                // it is taken from handler state.
                Kind::Linear | Kind::Once => {
                    if ret_borrows {
                        r.join(c.out.handed.own);
                        r.join(other);
                    }
                }
                Kind::Raise | Kind::Terminal => {}
            }
            // A borrow of the state reaches what the fields borrow through it.
            if r.state {
                r.deps = false;
            }
            if !r.within(declared) {
                excess.push((cl.span, self.excess_msg(h, cl, op, r, declared)));
            }
            results.insert(cl.op.clone(), declared);
        }
        let pinned: Fact = holds
            .values()
            .chain(pins.values())
            .chain(aborts.values())
            .flatten()
            .cloned()
            .collect();
        let pre = Precheck {
            pinned,
            results: std::sync::Arc::new(results),
            migrates,
            sched,
            effs: muted.into_iter().map(|c| c.map(|c| c.eff)).collect(),
            fin_moves,
            puts,
            op_puts,
            holds,
            pins,
            aborts,
            excess,
        };
        (pre, repeats)
    }

    /// The checker state a silent check of a clause changes that the same check run again
    /// would change again (`Repeat`): the capability uids it hands out, the region identities
    /// it makes, and the frame and abort holds it defers (`defer_frame_hold`,
    /// `defer_abort_hold`), these two by size, since a check only adds to them. A debug build
    /// starts logging what the check reads (`QuietRead`).
    fn quiet_mark(&mut self) -> QuietMark<'p> {
        QuietMark {
            uid: self.next_uid,
            sizes: self.quiet_sizes(),
            #[cfg(debug_assertions)]
            outer: self.quiet_reads.replace(Vec::new()),
            #[cfg(not(debug_assertions))]
            outer: None,
        }
    }

    /// `QuietMark::sizes`: region identity names made and their `name#n` counts summed, then
    /// the entries and causes of `frame_holds` and of `abort_holds`, and glue computations.
    fn quiet_sizes(&self) -> [usize; 5] {
        let held = |n: usize, f: &Fact| n + 1 + f.iter().len();
        [
            self.region_names.len(),
            self.region_names.values().sum(),
            (self.frame_holds.iter().flatten()).fold(0, |n, (_, f)| held(n, f)),
            (self.abort_holds.iter().flatten()).fold(0, |n, (_, f)| held(n, f)),
            // A repeat hits the memo instead of allocating the ghost check's capability IDs.
            self.view.glue_count(),
        ]
    }

    /// The reads logged since `m` (`quiet_mark`), handed on to the log of a check around it.
    #[cfg(debug_assertions)]
    fn quiet_reads_since(&mut self, m: &mut QuietMark<'p>) -> Vec<QuietRead<'p>> {
        let reads = std::mem::replace(&mut self.quiet_reads, m.outer.take()).unwrap_or_default();
        if let Some(outer) = &mut self.quiet_reads {
            outer.extend(reads.iter().copied());
        }
        reads
    }

    /// What a silent clause check begun at `m` (`quiet_mark`) leaves a repeat of it to do, if a
    /// repeat may be skipped: none when the check made a region identity, which the repeat
    /// would make under a new `name#n`, or added a frame or abort hold, whose fact may name a
    /// capability uid the repeat would hand out anew.
    #[cfg_attr(not(debug_assertions), allow(unused_mut))]
    fn repeat_since(&mut self, mut m: QuietMark<'p>) -> Option<Repeat<'p>> {
        #[cfg(debug_assertions)]
        let reads = self.quiet_reads_since(&mut m);
        #[cfg(not(debug_assertions))]
        let reads = Vec::new();
        (self.quiet_sizes() == m.sizes).then_some(Repeat {
            uids: self.next_uid - m.uid,
            reads,
        })
    }

    /// R-HandOut clause 6: what clause `cl` may hand out (`got`) beyond what `op`'s
    /// declaration lets `h`'s clauses hand out (`declared`).
    fn excess_msg(
        &self,
        h: &HandlerDecl,
        cl: &Clause,
        op: &OpDecl,
        got: OpResult,
        declared: OpResult,
    ) -> String {
        let mut what = Vec::new();
        if got.state && !declared.state {
            what.push(format!("a borrow of `{}`'s state", h.name));
        }
        let fields_borrow = h.fields.iter().any(|f| self.idx.carries_borrow(&f.ty));
        if got.deps && !declared.deps {
            what.push(match fields_borrow {
                true => format!("what `{}`'s fields borrow", h.name),
                false => "what an outer capability's op result borrows".to_string(),
            });
        }
        if got.inst && !declared.inst {
            what.push("a borrow of a capability's state".to_string());
        }
        if got.frame && !declared.frame {
            what.push("a borrow of an argument".to_string());
        }
        let declares = op.ret.declared_origins().is_some();
        let fix = match &op.ret {
            _ if declares && got.state && !declared.state => {
                ": add `self` to its result's declared origins"
            }
            _ if declares && got.inst => ": declared origins name no other capability's state",
            _ if !declares && got.deps && fields_borrow && self.idx.is_trait_effect(&h.effect) => {
                ": a trait effect's op declaring no origins lends only what its borrow-carrying parameters reach and, where its row names a lending effect, the state of the capabilities its handler is given"
            }
            _ if got.state => ": its result holds no borrow of a type the handler's fields hold",
            _ => "",
        };
        format!(
            "clause `{}` may hand out {}, which `{}`'s signature does not admit{fix}",
            cl.op,
            what.join(" and "),
            op.name
        )
    }

    /// The answer type the clauses fix, with where: checked silently with an abstract `R`, the
    /// first clause value that reaches the `with` (a non-tail clause's result, a `fallible`
    /// clause's `abort` value) or place `R` meets a concrete type (`resume k(v)`'s result
    /// returned as a `tail` clause's or used as another type), in clause order, then
    /// `finally`'s; `None` when `R` stays abstract (R-Clause's τ_R).
    ///
    /// A clause `repeats` gives (one per clause `clause_precheck` checked) is not checked
    /// again: it fixes nothing, and its check would read only what the precheck's read, in
    /// the same order, so it would create no instance and leave the checker as the precheck's
    /// left it but for the uids it hands out, which are drawn here (`Repeat`).
    fn clause_with_ty(
        &mut self,
        ctx: &Ctx,
        h: &'p HandlerDecl,
        cls: &Clauses,
        info: &CapInfo,
        repeats: &[Option<Repeat<'p>>],
    ) -> Option<(Ty, Span)> {
        let r = Ty::Answer(ANSWER_TOP);
        let none = Eff::default();
        self.mute += 1;
        let saved = self.answer_hint.replace(None);
        let mut fixed = None;
        let args = self.handled_effect(h, &[]);
        let mut repeats = repeats.iter();
        for cl in &h.clauses {
            let Some(op) = self.op_subst(&h.effect, &args, &cl.op) else {
                continue;
            };
            if let Some(Some(rep)) = repeats.next()
                && self.trial.is_none()
            {
                self.skip_repeat(rep, (ctx, h, cl, &op, cls));
                continue;
            }
            let c = self.check_clause(ctx, h, cl, &op, cls, &r, &none, None);
            // A `fallible` clause's value resumes; only its `abort` value reaches the `with`.
            let ty = match cl.kind {
                Kind::Tail | Kind::Terminal => None,
                Kind::Fallible => c.abort_ty,
                Kind::Raise | Kind::Linear | Kind::Once => Some(c.ty),
            };
            fixed = (ty.filter(fixes_answer).map(|t| (t, cl.span)))
                .or_else(|| self.answer_hint.clone().flatten());
            if fixed.is_some() {
                break;
            }
        }
        if fixed.is_none()
            && let Some(fb) = &h.finally
        {
            self.check_finally(ctx, h, fb, info, cls, &r, &none);
            fixed = self.answer_hint.clone().flatten();
        }
        self.answer_hint = saved;
        self.mute -= 1;
        fixed
    }

    /// `clause_with_ty`'s check of clause `cl` that `rep` stands in for: the uids it would
    /// hand out. A debug build runs the check too and holds it to what `rep` says: it fixes
    /// no answer type, changes the state `quiet_mark` reads as the precheck's did, leaves a
    /// trial's count alone and reads of `view` only what the precheck's check of `cl` read,
    /// so that it is first to read nothing, the answer typed `R` there and `Ty::Error` here.
    fn skip_repeat(
        &mut self,
        rep: &Repeat<'p>,
        (ctx, h, cl, op, cls): (&Ctx, &HandlerDecl, &Clause, &OpDecl, &Clauses),
    ) {
        #[cfg(debug_assertions)]
        {
            let mut before = self.quiet_mark();
            let (aborts, trial) = (self.abort_tys.len(), self.trial);
            let c = self.check_clause(
                ctx,
                h,
                cl,
                op,
                cls,
                &Ty::Answer(ANSWER_TOP),
                &Eff::default(),
                None,
            );
            let reads = self.quiet_reads_since(&mut before);
            let new = reads.iter().find(|r| !rep.reads.contains(r));
            assert!(
                c.abort_ty.is_none()
                    && self.answer_hint == Some(None)
                    && (self.abort_tys.len(), self.trial) == (aborts, trial)
                    && self.quiet_sizes() == before.sizes
                    && self.next_uid - before.uid == rep.uids
                    && new.is_none(),
                "clause `{}` of `{}`: its repeated silent check differs from its precheck (first new read: {new:?})",
                cl.op,
                h.name
            );
        }
        #[cfg(not(debug_assertions))]
        {
            let _ = (ctx, h, cl, op, cls);
            self.next_uid += rep.uids;
        }
    }

    /// The type of a clause's parameter, written `written`, where its op declares `declared`: the
    /// op's limits and `portable` on each `fn` type in it, which are all a perform holds what it
    /// passes to (R-Conform clause 9). What the clause writes of either that the op does not
    /// declare goes to `undeclared`, with what the op declares there.
    fn op_param_ty(
        &self,
        written: &Ty,
        declared: &Ty,
        undeclared: &mut Vec<(String, String)>,
    ) -> Ty {
        if written == declared || !written.same_head_up_to_regions(declared) {
            return written.clone();
        }
        let args: Vec<Ty> = (written.args().zip(declared.args()))
            .map(|((_, w), (_, d))| self.op_param_ty(w, d, undeclared))
            .collect();
        let mut ty = written.with_args(args);
        if let (Ty::Fn(w), Ty::Fn(d)) = (&mut ty, declared) {
            let bound = |l: &BoundExpr| self.idx.resolve_bound(l);
            if let Some(l) = &w.limit
                && d.limit.as_ref().map(bound) != Some(bound(l))
            {
                let declares = (d.limit.as_ref())
                    .map_or_else(|| "no limit".into(), |l| format!("`within {l}`"));
                undeclared.push((format!("within {l}"), declares));
            }
            if w.portable && !d.portable {
                undeclared.push(("portable".into(), "it not `portable`".into()));
            }
            w.limit.clone_from(&d.limit);
            w.portable = d.portable;
        }
        ty
    }

    /// Checks clause `cl` at a `with`. `own` is its effect without what the bodies it resumes
    /// do, from the silent check (`None` when this is that check); it stands in for the body's
    /// effect only where that holds a resumed body's edges.
    #[allow(clippy::too_many_arguments)]
    fn check_clause(
        &mut self,
        ctx: &Ctx,
        h: &HandlerDecl,
        cl: &Clause,
        op: &OpDecl,
        cls: &Clauses,
        with_ty: &Ty,
        resume_eff: &Eff,
        own: Option<&Eff>,
    ) -> ClauseCheck {
        let base = ctx.level.inner();
        let aborts_mark = self.abort_tys.len();
        // What the clause's code carries across a move on the path of an abort out of a
        // callback argument is its own (`ClauseCheck::aborts_args`), not the enclosing unit's.
        let cb_outer = self.cb_abort_holds.replace(BTreeMap::new());
        let role = self.idx.role(&h.effect);
        let cross = h.attrs.dispatch == Dispatch::Cross;
        // An allocator's op signatures name its instance's region `_` (R-Home clause 14): its
        // own (`SELF_REGION`), or the one its `region c` capability serves.
        let inst_reg = role.allocator().then(|| match &h.attrs.region_from {
            None => SELF_REGION.to_string(),
            Some(c) => (cls.inst_caps.iter())
                .find(|(n, _)| n == c)
                .and_then(|(_, ci)| ci.sig.region.clone())
                .unwrap_or_else(|| AMBIENT.to_string()),
        });
        let at_inst = |t: &Ty| match &inst_reg {
            Some(r) => t.subst_region(AMBIENT, r),
            None => t.clone(),
        };
        let op = &OpDecl {
            params: (op.params.iter())
                .map(|p| Param {
                    ty: at_inst(&p.ty),
                    ..p.clone()
                })
                .collect(),
            ret: at_inst(&op.ret),
            ..op.clone()
        };
        let clause = ClauseCtx {
            base,
            kind: cl.kind,
            allocator: role.allocator(),
            held: (cl.params.iter().zip(&op.params))
                .filter(|(_, d)| d.held)
                .map(|(p, d)| {
                    let g = (d.group.as_ref())
                        .and_then(|g| op.params.iter().position(|q| q.name == *g))
                        .and_then(|i| cl.params.get(i));
                    (p.name.clone(), g.map(|q| q.name.clone()))
                })
                .collect(),
            limits: (cl.params.iter().zip(&op.params))
                .filter_map(|(p, d)| match &d.ty {
                    Ty::Fn(f) => Some((p.name.clone(), self.idx.resolve_bound(f.limit.as_ref()?))),
                    _ => None,
                })
                .collect(),
            lent: (cl.params.first())
                .filter(|_| {
                    cl.op == RESIZE_OP && self.idx.includes(&h.effect, Role::Alloc.effect())
                })
                .map(|p| p.name.clone()),
            finally: false,
            op_ret: Some(op.ret.clone()),
            own_storage: introduces_region(&self.idx, h).then(|| SELF_REGION.to_string()),
            storage_operands: Rc::new(if introduces_region(&self.idx, h) {
                storage_operands(h).into_iter().map(|(at, ..)| at).collect()
            } else {
                BTreeSet::new()
            }),
            fixed_row: (!self.idx.canons_naming(&h.name).is_empty()
                && !self.idx.trait_row(&h.effect).contains(&"Panic"))
            .then(|| h.effect.clone()),
            // A run of a clause that a non-tail drive's loop makes takes a frame chunk.
            frame_cap: Some(self.idx.handler_frames(h))
                .filter(|f| f.runs)
                .and_then(|f| f.cap)
                .and_then(|j| cls.inst_caps.iter().find(|(n, _)| *n == h.caps[j].name))
                .map(|(_, c)| c.uid),
            ..cls.finally_ctx(h, with_ty)
        };
        // A `held` parameter is kept past the perform only by `task(f)`, a `held(g)` one by
        // `task_in(g, f)` (R-Held clauses 1, 11), or forwarded (`check_perform`).
        for (at, grouped) in held_misuses(&cl.body, &clause.held) {
            let msg = match grouped {
                false => {
                    "a `held` op parameter is used only as `task(f)`: the task runs after the clause returns, under the handler's delimiter"
                }
                true => {
                    "a `held(g)` op parameter is used only as `task_in(g, f)`, `g` this clause's own group parameter, unassigned: the task counts in the group its perform site named"
                }
            };
            self.err(Rule::Held, at, msg);
        }
        // A `Group` the clause is given by value is ended there, by `slot_group_close`, which
        // halts unless its tasks have all ended (R-Held clause 11).
        let groups: Vec<&str> = (cl.params.iter().zip(&op.params))
            .filter(|(_, d)| d.ty == Ty::Group)
            .map(|(p, _)| p.name.as_str())
            .collect();
        for at in group_param_misuses(&cl.body, &groups) {
            self.err(
                Rule::Held,
                at,
                "a `Group` op parameter is used only as `slot_group_close(self.s, g)`: that ends the group, and halts unless every task of it has ended",
            );
        }
        let who = format!("clause `{}`", cl.op);
        self.address_read(&who, (&op.ret, cl.span), &op.params, &cl.body);
        // The block `resize` lends is the caller's live allocation's (R-UnsafeScope clause 3).
        if let Some(m) = &clause.lent {
            for at in lent_misuses(&cl.body, m) {
                self.err(Rule::UnsafeScope, at, lent_msg(m));
            }
        }
        let (mut inner, mut iflow) =
            self.handler_local_ctx(h, base, clause, cls.inst_caps, None, resume_eff.clone());
        let arg_env = op_arg_env(&h.attrs, role, cl.kind);
        // Borrow parameters point into the perform site's frame, which a `raise` clause runs
        // after: the body has unwound by then (R-HandOut clause 1).
        let (kind, none) = (LocalKind::Frame, BTreeSet::new());
        let live = cl.kind != Kind::Raise;
        let frame = inner.declare_node(&mut iflow, kind, &cl.op, OUTER, live, none);
        inner.frame = Some(frame);
        inner.scopes.push(Scope::default());
        let mut params = Vec::new();
        let mut received = Vec::with_capacity(cl.params.len());
        if cl.params.len() != op.params.len() {
            self.err(
                Rule::Arity,
                cl.span,
                format!("clause `{}` takes {} parameters", cl.op, op.params.len()),
            );
        }
        let mut clause_param_refs = BTreeMap::new();
        // The stand-ins below the parameters' referents: what the perform site's arguments
        // hold, in its frame.
        let mut held_in_frame = BTreeSet::new();
        // What each callback parameter's caller, the perform site, may let it take.
        let mut admitted = BTreeMap::new();
        for (p, d) in cl.params.iter().zip(&op.params) {
            let pty = at_inst(&self.written_regions(&inner, &p.ty, p.ty_span));
            // The clause binds what the perform site passed: a parameter of the op's signature.
            self.expect_at(Position::FnParam, &d.ty, &pty, cl.span);
            let mut undeclared = Vec::new();
            let pty = self.op_param_ty(&pty, &d.ty, &mut undeclared);
            for (wrote, declares) in undeclared {
                let msg = format!(
                    "clause `{}` writes `{wrote}` in the type of `{}`, where op `{}` of `{}` declares {declares}: a perform holds what it passes to the op's declaration alone, so write `{wrote}` there or leave it out here",
                    cl.op, p.name, op.name, h.effect
                );
                self.err(Rule::Conform, p.ty_span, msg);
            }
            // A callback op argument: its edges are taken at the perform site, which cannot see
            // this clause, so the clause must admit there every edge the perform site may let
            // it take, those the op's declared limit admits (R-Envelope clauses 11, 12). A
            // `held` one the clause never runs: the perform site holds it to the declared limit
            // alone, not to what the clause's kind and receiver admit.
            if let Ty::Fn(..) = pty {
                let declared = self.declared_edges(&d.ty);
                let admits = if d.held {
                    declared
                } else {
                    arg_env.intersect(declared)
                };
                inner.callbacks.insert(p.name.clone(), admits);
                admitted.insert(p.name.clone(), admits);
            }
            let id = self.declare(&mut inner, &mut iflow, &p.name, pty.clone(), None, p.span);
            // Only a `cross` handler's clause can make it a task (R-Held clause 2), and only a
            // `cross` capability's perform takes a `move(…)` list.
            inner.locals[id].held_param = d.held && cross;
            if inner.callbacks.contains_key(&p.name) {
                inner.locals[id].callback = Some(p.name.clone());
            }
            // What it receives lives in the perform site's frame (`Home::Frame`). A `portable`
            // callback may still capture the perform site's locals by reference (R-Spawn judges
            // where it may run, not how long it lives): it depends on the frame like any other
            // borrow-carrying parameter (decision 3668).
            let home = entry::Home::Frame { node: frame, live };
            let r = self.receive(&mut inner, &mut iflow, (id, &pty), home);
            if let Some(ref_node) = r.nodes.clone().next() {
                clause_param_refs.insert(d.name.clone(), ref_node);
                // As a function's (`check_fn_body`): the referent and every stand-in below it
                // are storage the clause's exit judges (`leave_unit`).
                if self.has_mut_borrow(&pty) {
                    inner.out_referents.extend(r.nodes.clone().map(|n| (n, id)));
                }
            }
            inner.referents.extend(r.behind.iter().copied());
            held_in_frame.extend(r.behind.iter().copied());
            received.push((id, r, p.span));
            params.push(id);
            // R-Spawn at the perform site checked what a `held` or `portable` callback hands
            // over; only the op's `portable` was checked there, not the clause's.
            let portable = matches!(&d.ty, Ty::Fn(f) if f.portable);
            inner.locals[id].portable_cb = (d.held && cross) || portable;
        }
        // R-HandOut clause 7: an unlent result may hand out what the referent of the op's one
        // borrow-carrying parameter holds through shared borrows only; a value read through
        // that referent holds what it holds (`read_origins`), in a parametric clause too (a
        // `clone` pushing `*x` per item of `self.xs.iter()`). With two such parameters a read
        // could not tell whose referent's contents it holds, which `keep` and declared origins
        // judge (R-HandOut clauses 4, 6), so reads stay whole there.
        let contents_read = !returns_to_with(cl.kind)
            && self.unlent_result(&h.effect, &op.name)
            && clause_param_refs.len() == 1
            && self.holds_shared_only(op);
        let shared_held = contents_read && !self.parametric_result(h, op);
        if let Some(c) = &mut inner.clause {
            let c = Rc::make_mut(c);
            c.clause_param_refs = clause_param_refs.clone();
            c.contents_read = (clause_param_refs.values().copied())
                .next()
                .filter(|_| contents_read);
        }
        if let Some(k) = &cl.cont {
            // A binder on a non-suspending clause is W-Cont; typing it `Cont` would cascade R-Linear.
            let t = if cl.kind.suspends() {
                Ty::Cont(Box::new(op.ret.clone()), cl.kind)
            } else {
                Ty::Error
            };
            let id = self.declare(&mut inner, &mut iflow, k, t, None, cl.span);
            iflow.set_owner(id, Owner::OwnCont);
        }
        inner.ret_ty = Some(match cl.kind {
            Kind::Tail | Kind::Fallible => op.ret.clone(),
            Kind::Raise | Kind::Linear | Kind::Once => with_ty.clone(),
            Kind::Terminal => Ty::Never,
        });
        inner.body_scope = inner.scopes.len();
        self.lend_storage(h, &mut inner, &mut iflow);
        // A `tail` or `fallible` clause's returns owe the op's well-formed result facts, as a
        // body's (R-EnsureFact clause 7), the very atoms each perform assumes.
        let promise = self.op_promise(&h.effect, op);
        let names: Vec<&str> = cl.params.iter().map(|p| p.name.as_str()).collect();
        self.enter_ensures(&mut inner, &mut iflow, (&promise, &names, cl.body.id));
        self.handed.push(Handed::default());
        let cl_exp = inner.ret_ty.clone();
        // Nodes from here on are the body's own: its locals and what it borrowed.
        let body_nodes = inner.locals.len();
        // The result of a clause whose op returns a `Group` may be one (R-Held clause 11).
        if op.ret == Ty::Group {
            self.group_spots.extend(cl.body.tail.iter().map(|t| t.id));
        }
        let ExprInfo {
            mut ty,
            mut eff,
            mut origins,
            mut owner,
            ..
        } = self.check_block_typed(&mut inner, &mut iflow, &cl.body, cl_exp.as_ref());
        let handed = self.handed.pop().expect("clause entry");
        if op.terminates && self.idx.is_canon_bound(&h.name) {
            eff.diverge_through_caps_only();
        }
        // A task a forwarding handler hands on may capture its token and perform its ops where
        // no frame of its `with` is on the task's stack (R-Held clause 8): its clauses take no
        // edge there.
        let edges = !(eff.susp.is_empty() && eff.aborts.is_empty() && eff.raises.is_empty());
        if (cl.kind != Kind::Tail || edges) && !forward_targets(&self.idx, h).is_empty() {
            self.err(
                Rule::Held,
                cl.span,
                format!("`{}` forwards `held` arguments, so its clauses are `tail` and suspend or abort through no capability: a task it forwards may perform `{}` where no frame of its `with` is on the task's stack (R-Held clause 8)", h.name, cl.op),
            );
        }
        // R-HandOut clause 2: the clause's value leaves it on every exit, for the perform site (a
        // tail-like clause's, the op result) or the `with` (any other's): a hand-out, judged by
        // every node it may reach, the clause's parameters and the frame included where the
        // destination outlives them (`handed_value`).
        let tail_at = cl.body.tail.as_ref().map_or(cl.body.end, |t| t.span);
        let to_with = returns_to_with(cl.kind);
        // R-HandOut clause 8: no borrow of state some code may write leaves the clause, judged
        // by type first and then by the places the value's loans name.
        let lends_written = self.state_lends_written(&h.fields, &op.ret);
        let allow = OpResult {
            state: !to_with,
            frame: !to_with,
            ..OpResult::default()
        };
        let allow_for = |s: &Self, cx: &Ctx, fl: &Flow, os: &BTreeSet<usize>| {
            let kept =
                allow.state && lends_written && !s.lends_unwritten_only(cx, fl, &h.fields, os);
            let allow = OpResult {
                state: allow.state && !kept,
                ..allow
            };
            (allow, kept)
        };
        let value = match to_with {
            true => format!(
                "the value of `{}` clause `{}`, the `with`'s,",
                cl.kind, cl.op
            ),
            false => format!("the value of clause `{}`, the op result,", cl.op),
        };
        // R-HandOut clause 7: under parametricity the value borrows only through `h`'s type
        // parameters, whose values the clause was given or read out of storage, so what it
        // borrows was there before the body ran: none of the body's own nodes (a local, the
        // element a borrow of it reached) is among them, though a copy read through one
        // carries its origins.
        let parametric = self.parametric_result(h, op);
        let before_body = |os: &BTreeSet<usize>| -> BTreeSet<usize> {
            match parametric {
                true => os.iter().copied().filter(|&o| o < body_nodes).collect(),
                false => os.clone(),
            }
        };
        // R-ShapeStable clause 6: an op result declared to borrow from parameter `v` may borrow
        // into the shape of what `v` reaches; the perform site ties it to its own (clause 7). An
        // unlent result may borrow into the shape of what its parameter's referent holds through
        // shared borrows only, the frame's storage and the stand-ins below the referent
        // (R-HandOut clause 7): the loans the perform site's argument holds freeze it while the
        // result lives (W-Type clause 15).
        // It may borrow into the shape of what a value parameter (`x: T` at `T = &B`) borrows,
        // where nothing that reaches is written through a borrow: the perform site gives its
        // result all that the argument holds, whose loans freeze it (R-HandOut clause 9).
        let unlent = self.unlent_params(&h.effect, &op.name);
        let lent_whole = |i: usize| unlent.as_ref().is_some_and(|b| b.get(i) == Some(&false));
        let lends_from: BTreeSet<usize> = match (op.ret.declared_origins(), to_with) {
            (Some(declared), false) => (declared.iter())
                .filter_map(|p| clause_param_refs.get(p.path.first()?).copied())
                .collect(),
            (None, false) => (received.iter().enumerate())
                .filter(|&(i, (id, ..))| {
                    lent_whole(i) && !self.has_mut_borrow(inner.locals[*id].ty())
                })
                .flat_map(|(_, (_, r, _))| r.nodes.clone().chain(r.behind.iter().copied()))
                .chain(
                    (shared_held.then_some(frame).into_iter())
                        .chain(held_in_frame)
                        .filter(|_| shared_held),
                )
                .collect(),
            _ => BTreeSet::new(),
        };
        // An op result's declared origins, at each exit; the shapes of what they refuse are told
        // by that report.
        let declared = |s: &mut Self, cx: &Ctx, fl: &Flow, os: &BTreeSet<usize>, at: Span| {
            if to_with {
                return BTreeSet::new();
            }
            s.check_declared_ret_origins(
                cx,
                fl,
                &op.ret,
                &clause_param_refs,
                Some(frame).into_iter().chain(cx.instance_nodes(fl)),
                os,
                at,
                &format!("clause `{}`", cl.op),
                Rule::HandOut,
            )
        };
        let mut left = false;
        let named = format!("clause `{}`", cl.op);
        if !iflow.dead {
            self.result_loans(&inner, &iflow, (&ty, &origins), &named, tail_at);
            let o = before_body(&origins);
            let refused = declared(self, &inner, &iflow, &origins, tail_at);
            let tied = &inner.reach_shapes(&iflow, &lends_from) | &refused;
            let handed = (&ty, &o, &tied);
            let allow = allow_for(self, &inner, &iflow, &o);
            left = (self.handed_value(&inner, &iflow, handed, allow, &value, tail_at)).1;
        }
        if let Some((rf, vals)) = iflow.exits.remove(&(OUTER, false)) {
            self.release_at_returns(&mut inner, &rf, &vals);
            let lent = inner.reach_shapes(&rf, &lends_from);
            for v in &vals {
                self.result_loans(&inner, &rf, (&v.ty, &v.origins), &named, v.val_span);
                let o = before_body(&v.origins);
                let refused = declared(self, &inner, &rf, &v.origins, v.val_span);
                let tied = &lent | &refused;
                let handed = (&v.ty, &o, &tied);
                let allow = allow_for(self, &inner, &rf, &o);
                left |= (self.handed_value(&inner, &rf, handed, allow, &value, v.val_span)).1;
                owner = owner.join(v.owner);
                ty = join_ty(&ty, &v.ty).unwrap_or(ty);
                origins.extend(v.origins.iter().copied());
            }
            self.absorb(&mut inner, &mut iflow, rf, cl.span);
        }
        // A value naming a region that ends here is not typed against the `with`'s again.
        if left {
            ty = Ty::Error;
        }
        let fields = (&cls.fields[..], h.name.as_str());
        let (mut out, within) = self.clause_escape(
            &inner,
            &iflow,
            (cl, op, fields),
            &received,
            &origins,
            handed,
        );
        if parametric {
            out.result.state = false;
            out.result.frame = false;
        } else if unlent.is_some() {
            // R-HandOut clause 7: what a value parameter (`x: T`) borrows the perform site gets
            // back as that argument's, and, where the one borrow-carrying parameter holds what it
            // holds through shared borrows only (`shared_held`), what its referent holds, the
            // frame, as what that argument's referent holds; a declared borrow's referent itself
            // is refused. A value read through the referent holds what it holds (`read_origins`);
            // one borrowed of it, the referent.
            let values: BTreeSet<usize> = (op.params.iter().enumerate())
                .filter(|&(i, _)| lent_whole(i))
                .filter_map(|(_, p)| clause_param_refs.get(&p.name).copied())
                .collect();
            let mut seen = BTreeSet::new();
            let mut work: Vec<usize> = origins.iter().copied().collect();
            while let Some(o) = work.pop() {
                if seen.insert(o) && !values.contains(&o) {
                    work.extend(iflow.origins(o).iter().copied());
                }
            }
            // A borrow of what a value parameter borrows (`&x.id`) carries all that lies there,
            // the frame its referent depends on among it. What is read out of a declared
            // borrow's referent beside a value parameter carries that referent (`contents_read`).
            let through_value = (seen.intersection(&values))
                .any(|&v| iflow.reach(iflow.origins(v)).contains(&frame));
            let held = |x: usize| (shared_held || through_value) && x == frame;
            out.result.frame =
                (seen.iter()).any(|&x| !values.contains(&x) && !held(x) && inner.is_frame(x));
        }
        // A clause that runs at the `with`'s delimiter and resumes a body takes that body's
        // edges, which are the `with` body's own, already the `with`'s: R-Conform reads its
        // effect without them (`own`, the precheck's). One that runs on its perform site
        // (`tail`, `fallible`, `terminal`) adds them to that site's. Its escapes (`eff` of the
        // result) keep every A and S edge through Δ_inst this check takes besides.
        let (mut eff, inst) = match own {
            Some(own) if returns_to_with(cl.kind) && writes_resume(&cl.body) => {
                (own.clone(), Some(eff.ab_susp_to(|l| l >= Level::nth(0))))
            }
            _ => (eff, None),
        };
        for (g, env) in &inner.callbacks {
            let may = admitted.get(g).copied().unwrap_or(arg_env);
            if *env != may {
                self.err(
                    Rule::Envelope,
                    cl.span,
                    format!("clause `{}` calls op argument `{g}` where R-Edge admits only {env}; an op argument's callback may take {may}: {}", cl.op, eff::to_admit(*env, &format!("where `{}` declares `{}`", h.effect, cl.op))),
                );
            }
        }
        // The perform site cannot see which capabilities of Δ_inst this clause calls its op
        // arguments with, so it could not check what they hand an op of one (R-NoReentry).
        for (g, _, uid) in &std::mem::take(&mut eff.given) {
            if let Some((n, _)) = cls.inst_caps.iter().find(|(_, c)| Some(c.uid) == *uid)
                && inner.callbacks.contains_key(g)
            {
                self.err(
                    Rule::NoReentry,
                    cl.span,
                    format!("clause `{}` calls op argument `{g}` with `{n}`; the perform site cannot check that `{g}` hands an op of it no code that enters `{n}`", cl.op),
                );
            }
        }
        eff.join(self.end_scope(
            &mut inner,
            &mut iflow,
            (Point::End(cl.body.id), cl.body.end),
        ));
        self.clause_callbacks_beside(&inner, cl);
        if returns_to_with(cl.kind) {
            let what = format!(
                "the value of `{}` clause `{}`, the `with`'s,",
                cl.kind, cl.op
            );
            self.owned_out(&ty, owner, &what, cl.span);
        }
        match cl.kind {
            Kind::Tail | Kind::Fallible => self.expect_ty(&op.ret, &ty, cl.span),
            Kind::Raise | Kind::Linear | Kind::Once => self.expect_ty(with_ty, &ty, cl.span),
            Kind::Terminal => {
                if !eff.aborts.is_empty() {
                    let at = eff.edge_site(ONLY_A).unwrap_or(cl.span);
                    self.err_blamed(
                        Rule::Conform,
                        at,
                        format!("an A edge escapes `terminal` clause `{}`", cl.op),
                        Vec::new(),
                        vec![eff.aborts_why(|_| true)],
                    );
                } else if !matches!(ty, Ty::Never | Ty::Error) {
                    self.err(Rule::Conform, cl.span, format!("`terminal` clause `{}` can return; every path must end in an outer terminal op", cl.op));
                }
                if eff.diverge {
                    self.err_blamed(
                        Rule::Conform,
                        eff.diverge_site().unwrap_or(cl.span),
                        format!("`terminal` clause `{}` performs `diverge`; the termination restriction requires it to reach an outer terminal op", cl.op),
                        Vec::new(),
                        vec![eff.diverge_why()],
                    );
                }
                // What it runs that it was handed and does not see, an owner's backing
                // (R-Owner clause 7): no charge of a use
                // names its `diverge`, and no caller holds it for the clause (R-BoundSupply
                // clause 4), so the restriction admits none. Its names admit every use.
                if let Some(what) = self.unseen_run(&inner, &iflow, &eff.backs) {
                    let msg = format!(
                        "`terminal` clause `{}` runs {what} it was handed, whose clauses it does not see and which may diverge; the termination restriction admits only what the clause sees",
                        cl.op
                    );
                    let held = vec![Held::Unseen(msg, ChargedBy::Extent)];
                    self.enter_extent(&Extent::terminates(cl.span), held);
                }
            }
        }
        // R-Conform: a `terminal` clause's escaping edges are ∅ (its A edge is reported above).
        let mut esc = eff.edges();
        esc.a &= cl.kind != Kind::Terminal;
        // An allocator clause that suspends is reported as such, not as a kind mismatch.
        let allocator = role.allocator();
        if allocator && esc.s {
            self.err_blamed(
                Rule::AllocNoSuspend,
                eff.edge_site(ONLY_S).unwrap_or(cl.span),
                format!("`{}` clause `{}` may suspend; every allocation site would become a suspension point", h.effect, cl.op),
                Vec::new(),
                vec![eff.susp_why(|_| true)],
            );
            esc.s = false;
        } else if allocator && (eff.sched || eff.migrates()) {
            // Inside the clause too: a suspension it handles itself is a scheduling point, and
            // may migrate the thread, both at every allocation site (decision 139).
            let mut why = eff.sched_why();
            why.extend(eff.strict_why());
            self.err_blamed(
                Rule::AllocNoSuspend,
                cl.span,
                format!("`{}` clause `{}` may reach a scheduling point or migrate the task, even through a handler it installs; every allocation site would become one", h.effect, cl.op),
                Vec::new(),
                vec![why],
            );
        }
        let allowed = cl.kind.edges();
        if !esc.subset(allowed) {
            let extra = esc.minus(allowed);
            let who = format!("`{}` clause `{}`", cl.kind, cl.op);
            // What a body it resumes takes is no op's of its own, and each edge that body's to drop.
            let faults = match eff.breach(extra) {
                Some(x) if x.op.is_none() => eff.beyond(Edges::ALL.minus(extra)),
                x => x.into_iter().collect(),
            };
            for x in faults {
                let at = x.at.unwrap_or(cl.span);
                // The kind is the op's declaration, the library's choice: say which one admits it.
                let fix = match cl.kind {
                    Kind::Tail if x.verb == "abort" => format!(
                        " (an op declared without a kind is `tail`; to let its clauses abort, declare `{}` `fallible` in `{}`)",
                        cl.op, h.effect
                    ),
                    _ => String::new(),
                };
                let msg = format!("{}{fix}", x.against(&who));
                let notes = self.way(&x, Some(at)).into_iter().collect();
                self.err_blamed(Rule::Conform, at, msg, notes, vec![x.why]);
            }
        }
        // What the clause holds across its calls of callback arguments: the perform site
        // knows neither the frame's portability nor another callback's captures.
        let mut pins_args = Fact::new();
        for p in inner.pins.values() {
            pins_args.extend(p.why.iter().flat_map(|(_, _, w)| held(w)));
            let opaque = p.nodes.iter().any(|&n| {
                let l = &inner.locals[n];
                n == frame || (l.closure.is_none() && matches!(l.ty(), Ty::Fn(..)))
            });
            if opaque {
                pins_args.insert(Cause::Fixed);
            }
        }
        let holds_frame = inner.marks_of(inner.frame).held_why();
        if let Some(inst) = inst {
            eff.join(inst);
        }
        let puts = self.unit_puts(&inner);
        let aborts_args = (std::mem::replace(&mut self.cb_abort_holds, cb_outer).into_iter())
            .flatten()
            .flat_map(|(_, why)| why)
            .collect();
        ClauseCheck {
            eff,
            resumed: inner.resumed,
            out,
            ty,
            // The first abort value's type that may fix the `with`'s: none mentioning a
            // reported mistake, which `clause_with_ty` would take as concrete (`&Error`).
            abort_ty: (self.abort_tys.drain(aborts_mark..))
                .find(|t| *t != Ty::Never && !has_error(t)),
            holds_frame,
            state: inner.state_marks(),
            pins_args,
            aborts_args,
            puts,
            within,
            // A raw store hands the value to storage that destroys it (R-Canon clause 11).
            destroys: (inner.destroyed_tparams.into_iter())
                .chain(inner.stored_tparams.keys().cloned())
                .collect(),
            stores: inner.stored_tparams,
            pools: inner.destroy_pools.into_inner(),
        }
    }

    /// What a clause or `finally` writes of region storage, seen from the code installing its
    /// handler and from its trait bound (R-Canon): a region an owner local of its own binds is
    /// gone by then, as a function body's is from its caller (`sig_regions`).
    fn unit_puts(&self, inner: &Ctx) -> BTreeSet<Storage> {
        let own = |r: &str| {
            matches!(inner.region_binder(r), Some(id)
                if matches!(inner.locals[id].kind, LocalKind::Var(_)))
        };
        (inner.region_writes.iter())
            .filter(|g| !g.region().is_some_and(own))
            .cloned()
            .collect()
    }

    /// R-Store and R-HandOut at the end of a clause. What it stores through an `&mut` parameter
    /// lands in the perform site's storage: it may borrow only that frame and what the handler's
    /// fields borrow, never the clause's locals or the handler's state, and what it stores behind
    /// the fields of handler `fields.1`, `fields.0`, is judged as behind a parameter
    /// (`leave_self`). Its value is a hand-out, judged where it leaves (`handed_value`); this
    /// returns what it borrows of the handler, and the parameters it may store within.
    fn clause_escape(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        (cl, op, fields): (&Clause, &OpDecl, (&[Param], &str)),
        received: &[(usize, entry::Received, Span)],
        result: &BTreeSet<usize>,
        handed: Handed,
    ) -> (ClauseOut, BTreeSet<Option<usize>>) {
        let reached = flow.reach(result);
        let out_result = ctx.borrowed_of(&reached);
        let mut stores = OpResult::default();
        // A store lands in storage outside the clause on every exit: its return, and each
        // abort past the `with` (to a Δ_inst capability or outer handler).
        let own = ctx.level.outer();
        debug_assert!(
            flow.unwinding.is_empty(),
            "an abort path stopped past its `with`"
        );
        let exits: Vec<(&Flow, Fact)> = std::iter::once((flow, fixed()))
            .chain((flow.aborted.range(..own)).map(|(_, f)| (f, held(&f.abort_why))))
            .collect();
        let params: Vec<usize> = received.iter().map(|&(id, ..)| id).collect();
        let all: Vec<(usize, &entry::Received, Span)> =
            received.iter().map(|(id, r, at)| (*id, r, *at)).collect();
        // What is kept of parameter `q`, of `r`: what it borrows, or what lies behind that, as past
        // an element of a slice it lends.
        let kept_of = |q: usize, r: &BTreeSet<usize>| {
            let (_, x, _) = all.iter().find(|(p, ..)| *p == q)?;
            x.nodes.clone().find(|n| r.contains(n))
        };
        let left = self.leave_unit(ctx, &exits, entry::Leave::Clause(&cl.op), &all);
        let who = format!("clause `{}` of `{}`", cl.op, fields.1);
        self.leave_self(ctx, &exits, &who, fields.0);
        if let Some(at) = ctx.unsafe_code {
            self.unseen_clause_store(ctx, (cl, op, fields.0), &params, at);
        }
        // A parameter the op does not declare `keep` is stored nowhere past the perform.
        let mut unkept = BTreeSet::new();
        for (id, reached) in left.reached {
            // `leave_unit` judges only the parameters it may write through, in order.
            let mine: BTreeSet<usize> = (all.iter().find(|(p, ..)| *p == id))
                .map_or_else(BTreeSet::new, |(_, r, _)| r.nodes.clone().collect());
            for ((st, _), r) in exits.iter().zip(&reached) {
                let o = ctx.borrowed_of(r);
                stores.deps |= o.deps;
                stores.inst |= o.inst;
                for (j, &q) in params.iter().enumerate().filter(|&(_, &q)| q != id) {
                    let Some(x) = kept_of(q, r) else {
                        continue;
                    };
                    if op.params.get(j).is_some_and(|p| p.keep) {
                        stores.args = true;
                    } else if unkept.insert((id, q)) {
                        let msg = format!(
                            "clause `{}` may store parameter `{}` through parameter `{}`, past the perform: `{}` does not declare it `keep`",
                            cl.op,
                            ctx.locals[q].label(),
                            ctx.locals[id].label(),
                            cl.op
                        );
                        let at =
                            (mine.iter().find_map(|&n| st.store_site(n, x))).unwrap_or(cl.span);
                        self.err(Rule::HandOut, at, msg);
                    }
                }
            }
        }
        let within = (received.iter().enumerate())
            .filter(|(_, (x, r, _))| ctx.stores_within(&exits, *x, &r.nodes.clone().collect()))
            .map(|(i, _)| Some(i))
            .chain(ctx.stores_within_self(&exits).then_some(None))
            .collect();
        let out = ClauseOut {
            result: out_result,
            stores,
            handed,
        };
        (out, within)
    }

    /// R-HandOut clause 4 and R-Store of what the `unsafe` block at `at` may store, which no
    /// origin follows: the clause may leave a borrow of what each of its parameters `params`
    /// lends where the types of another, or of the fields, admit one. A perform is told of none
    /// but what the op declares `keep`.
    fn unseen_clause_store(
        &mut self,
        ctx: &Ctx,
        (cl, op, fields): (&Clause, &OpDecl, &[Param]),
        params: &[usize],
        at: Span,
    ) {
        let tys: Vec<&Ty> = params.iter().map(|&p| ctx.locals[p].ty()).collect();
        let keeps = |j: usize| op.params.get(j).is_some_and(|p| p.keep);
        let kept = self.unseen_landing(&tys, &tys, |(i, j)| i != j && !keeps(j));
        if let Some((i, j)) = kept {
            let msg = format!(
                "clause `{}` may store parameter `{}` through parameter `{}`, past the perform, in its `unsafe` block, whose borrows nothing here follows: `{}` does not declare it `keep`",
                cl.op,
                ctx.locals[params[j]].label(),
                ctx.locals[params[i]].label(),
                cl.op
            );
            self.err(Rule::HandOut, at, msg);
        }
        let fields: Vec<Ty> = (fields.iter())
            .map(|f| match f.mutable {
                true => Ty::Borrow(Mutability::Mut, Box::new(f.ty.clone()), None),
                false => f.ty.clone(),
            })
            .collect();
        let fields: Vec<&Ty> = fields.iter().collect();
        if self.unseen_landing(&fields, &tys, |_| true).is_some() {
            let at = ctx.unsafe_store.unwrap_or(at);
            self.err(Rule::Store, at, super::expr::UNCONFINED);
        }
    }

    /// R-Escape at the end of `with c = H(..)` (`end`), whose value has type `ty` and holds
    /// `origins`: the instance and its state end there, with the region `H` introduced, which
    /// the instance binds, so no local or `&mut` parameter's referent outliving it may borrow
    /// them (`scope_end_escape`).
    fn with_exit(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        end: &WithEnd,
        (ty, origins): (&Ty, &BTreeSet<usize>),
    ) {
        let nodes = BTreeSet::from(end.gone);
        let ends = ScopeEnd {
            nodes: &nodes,
            what: end.what,
            end: end.span,
        };
        let value = (ty, origins, end.span);
        let holders = ctx.in_scope().chain(ctx.out_referents.keys().copied());
        let _ = self.scope_end_escape(ctx, flow, &ends, Some(value), holders);
    }

    /// The `with`'s exit (`run_finally`: its `finally`, then the state's drop) on every path
    /// that leaves the `with` `end` describes (expression `with`, at the current level), each on
    /// its own state, with the `held` tasks `tasks`: its end (`flow`), with its value `value`
    /// held; each structured exit crossing it, with the exit's values held, then `with_exit`'s
    /// escape checks; each abort crossing it, at its abort point, before the guards outside it
    /// (`unwind_past`). Returns the loans its entries meet and what the releases enter, and what
    /// the value holds past the exit (`run_finally`).
    fn leave_with(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (run, tasks): (&FinallyRun, &[usize]),
        end: &WithEnd,
        value: (&Ty, &BTreeSet<usize>, Span),
        with: Option<ExprId>,
    ) -> (Eff, BTreeSet<usize>) {
        // Out of a body that suspended on a `strict` handler, what leaves it (its value, an
        // exit's or an abort's) leaves a continuation that may have run on another thread
        // (R-Migrate clause 4).
        let handler = format!("`{}`", run.handler);
        if end.moved {
            let what = ("the `with`'s value", handler.as_str());
            self.crossing_check(ctx, flow, (value.0, value.1), what, value.2);
        }
        let label = || format!("the result of the with of {}", run.handler);
        let (mut out, mut held) =
            self.run_finally(ctx, flow, (run, tasks), &[value], &label, end.span);
        let label = || format!("the exit value crossing the with of {}", run.handler);
        let targets: Vec<(Level, bool)> = flow.exits.keys().copied().collect();
        for t in targets {
            let Some((mut ef, mut vals)) = flow.exits.remove(&t) else {
                continue;
            };
            let values: Vec<_> = (vals.iter())
                .map(|v| (&v.ty, &v.origins, v.val_span))
                .collect();
            let at = vals.first().map_or(end.span, |v| v.span);
            self.ended_state_loan(ctx, &ef, run, at);
            let pending: Vec<usize> = tasks.iter().copied().filter(|&id| ef.get(id)).collect();
            self.exits_beside(ctx, &mut ef, (run.entry, run.puts), &pending, end.span);
            let (e, after) =
                self.run_finally(ctx, &mut ef, (run, tasks), &values, &label, end.span);
            out.join(e);
            for (v, o) in vals.values_mut().zip(after) {
                Rc::make_mut(v).origins = o;
            }
            for &g in &end.gone {
                ef.set(g, false);
            }
            for v in &vals {
                self.owned_out(&v.ty, v.owner, "the exit value", v.val_span);
                self.with_exit(ctx, &ef, end, (&v.ty, &v.origins));
                if end.moved {
                    let what = ("the exit value", handler.as_str());
                    self.crossing_check(ctx, &ef, (&v.ty, &v.origins), what, v.val_span);
                }
            }
            flow.exits.insert(t, (ef, vals));
        }
        // Past the `with`, an exit crossing it ends the scopes out to the next it crosses.
        out.join(self.close_crossing_exits(ctx, flow));
        let level = ctx.level;
        // An abort crossing the `with` carries its value through `finally`, held there as the
        // `with`'s own value is (R-Edge clause 2).
        let carrying = || {
            format!(
                "the value the abort carries across the with of {}",
                run.handler
            )
        };
        let fin_what = format!("the `finally` of `{}`", run.handler);
        let mut exit =
            |c: &mut Self, ctx: &mut Ctx, ab: &mut Flow, (carried, at): (&InFlight, Span)| {
                let values: Vec<_> = (carried.values.iter())
                    .map(|(t, o, s)| (t, o, *s))
                    .collect();
                c.ended_state_loan(ctx, ab, run, at);
                if let Some(node) = run.reader {
                    c.state_lost(ctx, ab, (node, run.handler), "an abort", at);
                }
                let pending: Vec<usize> = tasks.iter().copied().filter(|&id| ab.get(id)).collect();
                c.exits_beside(ctx, ab, (run.entry, run.puts), &pending, end.span);
                out.join(
                    c.run_finally(ctx, ab, (run, tasks), &values, &carrying, end.span)
                        .0,
                );
                for &g in &end.gone {
                    ab.set(g, false);
                }
                c.carried_unknown(ctx, carried, run.eff, (&fin_what, end.span), at);
                if end.moved {
                    let what = ("the value the abort carries", handler.as_str());
                    for (t, o, s) in &carried.values {
                        c.crossing_check(ctx, ab, (t, o), what, *s);
                    }
                }
            };
        self.unwind_past(ctx, flow, (level, with), &mut exit);
        (out, held.pop().unwrap_or_default())
    }

    /// The answer-bound components type `ty` lacks, each with the fact that it does: the one
    /// definition a `with`'s check of its type against the bound (`view_check`) and its
    /// instantiation of answer causes both read. A clause destroying `R` runs its glue unseen,
    /// handed no capability (`Unseen::Glue`, R-Unseen), so quiet also asks that no glue it runs
    /// may reach a scheduling point or move the task by itself (R-Clause clause 9). An owner's
    /// backing it runs is the `with`'s, which sees the value (`check_with`'s answer release).
    /// `site`: the `with` whose type it is, for the glue summaries it reads.
    pub(super) fn answer_lacks(&mut self, ty: &Ty, site: Span) -> BTreeMap<IfaceStep, Fact> {
        use IfaceStep::*;
        if has_error(ty) {
            return BTreeMap::new();
        }
        let dr = self.drop_row(ty);
        let view = Unseen::Glue(&[]).view();
        let quiet = dr.atoms.is_empty()
            && dr.gets.is_empty()
            && dr.frees.is_empty()
            && !(dr.glue.iter()).any(|g| {
                g.s.drop.as_ref().is_some_and(|d| {
                    let own = Acts::own(&self.glue_summary(g.s, d, site));
                    own.beyond(view).is_some()
                })
            });
        let d = self.destr(ty);
        [
            (AnswerDestruct, d == Destr::Linear),
            (AnswerForget, d == Destr::Linear || self.must_destroy(ty)),
            (AnswerCopy, !self.is_copy(ty)),
            (AnswerPortable, !self.portable(ty)),
            (AnswerQuiet, !quiet),
        ]
        .into_iter()
        .filter(|(_, lacks)| *lacks)
        .map(|(s, _)| (s, answer_cause(ty, s)))
        .collect()
    }
}

/// A handler's answer type as a `with` of it sees it: its region binders renamed to the regions
/// the `with` instantiates them at, then its type parameters substituted (R-Region, R-Clause 7).
fn answer_at(t: &Ty, regions: &BTreeMap<String, String>, sub: &[(String, Ty)]) -> Ty {
    t.map_regions(&renamed(regions)).subst_ty(sub)
}

/// Adds `more`'s raw-store regions per type parameter to `into`.
fn merge_stores(
    into: &mut BTreeMap<String, BTreeSet<String>>,
    more: BTreeMap<String, BTreeSet<String>>,
) {
    for (tp, rs) in more {
        into.entry(tp).or_default().extend(rs);
    }
}

impl Ctx {
    /// In `finally`, the `self` fields code entering `enters` reads through the own
    /// capability's clauses: what a task doing so depends on until it runs.
    pub(super) fn reentry_deps(&self, enters: &VecSet<usize>) -> BTreeSet<usize> {
        match (&self.self_fields, self.own_cap) {
            (Some(owned), Some(own)) if enters.contains(&own) => {
                self.reentry.iter().filter_map(|f| owned.get(f)).collect()
            }
            _ => BTreeSet::new(),
        }
    }

    /// R-Spawn clause 21 where handler-local code resumes or cancels a continuation: a `held`
    /// task still running there (its scope has not ended) whose origins reach `*self` reads what
    /// the fields borrow beside the `with` body (`mark_beside`). A `local` handler's `held`
    /// record is not elsewhere: R-Held lets that handler neither make a task of it nor hand it
    /// on, so it never runs (decision 13510).
    pub(super) fn children_beside(&mut self, flow: &Flow) {
        let Some(d) = self.self_deps else { return };
        if !self.has_children {
            return;
        }
        let site = (self.in_scope())
            .filter(|&c| self.locals[c].kind.deferred() && self.locals[c].elsewhere && flow.get(c))
            .find(|&c| flow.reach(flow.origins(c)).contains(&d))
            .and_then(|c| self.locals[c].decl);
        if let Some(at) = site {
            self.mark_beside(at);
        }
    }

    /// What of the handler's storage a value reaching `reached` borrows, seen from handler-local
    /// code: its state, what its fields borrow, the perform site's frame, a Δ_inst state.
    fn borrowed_of(&self, reached: &BTreeSet<usize>) -> OpResult {
        let has = |n: Option<usize>| n.is_some_and(|n| reached.contains(&n));
        OpResult {
            args: false,
            state: has(self.self_state),
            deps: has(self.self_deps),
            frame: reached.iter().any(|&x| self.is_frame(x)),
            inst: reached.iter().any(|x| self.inst_states.contains(x)),
        }
    }

    /// The nodes of the handler instance whose clause or `finally` this is, and what they
    /// reach: its state, what its fields borrow, its Δ_inst states and instances. What a clause
    /// hands out of them is judged against its op's declaration (`declared_result`), not its
    /// declared origins.
    fn instance_nodes(&self, flow: &Flow) -> BTreeSet<usize> {
        let roots = (self.self_state.into_iter().chain(self.self_deps))
            .chain(self.inst_states.iter().copied())
            .chain(self.inst_nodes.iter().copied())
            .collect();
        flow.reach(&roots)
    }
}

/// The constraints on a handler's answer bound or resume envelope that `pick` selects.
fn iface_why(
    why: &[Constraint],
    pick: impl Fn(IfaceStep) -> bool,
) -> Vec<(IfaceStep, &Constraint)> {
    (why.iter())
        .filter_map(|c| match c.need {
            Need::Iface(s) if pick(s) => Some((s, c)),
            Need::Iface(_) | Need::Cap(..) => None,
        })
        .collect()
}

fn iface_notes(why: &[(IfaceStep, &Constraint)], handler: &str) -> Vec<Note> {
    (why.iter())
        .map(|(s, c)| Note {
            span: c.span,
            msg: format!("`{handler}` needs: {s}: {}", c.provenance()),
            surface: None,
        })
        .collect()
}

/// What the `finally` of the handler instance `node` (`info`), which names `named` and the
/// `self` fields `read`, captures while its body runs: the fields it reads, and the
/// capabilities it names, of Δ_inst and its own. Entering its own clauses reads the whole
/// state and uses Δ_inst, which the own token's portability covers (R-ShareCap).
fn cleanup(
    h: &HandlerDecl,
    facts: &WithFacts,
    sub: &[(String, Ty)],
    inst_caps: &[(&str, &CapInfo)],
    info: &CapInfo,
    node: usize,
) -> Cleanup {
    let fields: Vec<Param> = (h.fields.iter())
        .filter(|f| facts.fin_fields.contains(&f.name))
        .map(|f| Param {
            ty: f.ty.subst_ty(sub),
            ..f.clone()
        })
        .collect();
    let mut tokens: Vec<(String, CapInfo)> = (inst_caps.iter())
        .filter(|(n, _)| facts.fin_caps.contains(*n))
        .map(|&(n, c)| (n.to_string(), c.clone()))
        .collect();
    let own = (h.finally_cap.as_ref()).filter(|c| facts.fin_caps.contains(*c));
    tokens.extend(own.map(|c| (c.clone(), info.clone())));
    Cleanup {
        handler: h.name.clone(),
        node,
        reads_state: own.is_some() || !fields.is_empty(),
        fields,
        tokens,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A `tail` clause typed by nothing returns no value to its `with`, so a repeat of its silent
    /// check may be skipped; a `fallible` clause's `abort` value reaches the `with`.
    #[test]
    fn a_clause_fixes_the_answer_only_through_a_value_reaching_the_with() {
        let src = "effect E { tail op get() -> Int; fallible op fail() -> Int; }
handler H for E { tail get() { 1 } fallible fail() { abort(2) } }
fn main() -> Int { with h = H { h.get() } }";
        let prog = crate::Analysis::new("t.w", src)
            .into_program()
            .expect("parses");
        let h = (prog.handlers.iter()).find(|h| h.name == "H").expect("H");
        let fixes: Vec<(&str, bool)> = (h.clauses.iter())
            .map(|cl| (cl.op.as_str(), fixes_no_answer(cl)))
            .collect();
        assert_eq!(fixes, [("get", true), ("fail", false)]);
    }
}
