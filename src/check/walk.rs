//! Syntax walks: names an expression mentions, `self` field paths.

use std::ops::ControlFlow;

use super::*;

/// A node of a syntax walk: an expression, or the binder of a `let` statement with the
/// statement's span, its written type and its initialiser.
pub(crate) enum Node<'a> {
    Expr(&'a Expr),
    Let(&'a str, Span, Option<(&'a Ty, Span)>, &'a Expr),
}

pub fn walk_block<'a>(b: &'a Block, f: &mut impl FnMut(&'a Expr)) {
    walk_nodes(b, &mut |n| {
        if let Node::Expr(e) = n {
            f(e)
        }
    });
}

/// Every expression and `let` binder of `b`, at any depth (closures included).
pub(crate) fn walk_nodes<'a>(b: &'a Block, f: &mut impl FnMut(Node<'a>)) {
    let ControlFlow::Continue(()) = try_nodes(b, &mut |n| {
        f(n);
        ControlFlow::<std::convert::Infallible>::Continue(())
    });
}

/// `walk_nodes` in the same order, until `f` stops it with what it found.
fn try_nodes<'a, B>(
    b: &'a Block,
    f: &mut impl FnMut(Node<'a>) -> ControlFlow<B>,
) -> ControlFlow<B> {
    for s in &b.stmts {
        match s {
            Stmt::Let {
                name,
                init,
                span,
                ty,
                ty_span,
            } => {
                try_expr(init, f)?;
                f(Node::Let(
                    name,
                    *span,
                    ty.as_ref().map(|t| (t, *ty_span)),
                    init,
                ))?;
            }
            Stmt::Expr(e) => try_expr(e, f)?,
        }
    }
    match &b.tail {
        Some(t) => try_expr(t, f),
        None => ControlFlow::Continue(()),
    }
}

fn try_expr<'a, B>(e: &'a Expr, f: &mut impl FnMut(Node<'a>) -> ControlFlow<B>) -> ControlFlow<B> {
    f(Node::Expr(e))?;
    Child::Expr(e).try_children(&mut |c| match c {
        Child::Expr(x) => try_expr(x, f),
        Child::Block(b) => try_nodes(b, f),
    })
}

/// The calls in `bodies` (each a block under the parameters it binds) that may call a `dyn`
/// box (R-Dyn clause 8), by syntax alone. A called local is a closure, a callback parameter or
/// a box (W-FnValue), so a call may call a box when the binding its name resolves to
/// (`Bindings`) is neither a parameter of `fn` type nor a `let` of a closure (a literal,
/// another such local, or a block, `with` or both `if` branches ending in one); a name no value
/// binder binds is an item's.
pub(super) fn dyn_calls<'a>(bodies: &[(&'a [Param], &'a Block)]) -> HashSet<ExprId> {
    let names = Bindings::of(bodies);
    let mut out = HashSet::new();
    for (_, body) in bodies {
        walk_block(body, &mut |e| {
            if matches!(e.kind, ExprKind::Call { .. })
                && names.get(e).is_some_and(|i| !names.callback(i))
            {
                out.insert(e.id);
            }
        });
    }
    out
}

/// What binds a value name (`Bindings`).
#[derive(Clone, Copy)]
pub(super) enum Bind<'a> {
    Param(&'a Param),
    /// A `let`, with its initialiser.
    Let(&'a Expr),
    /// A binder of an arm of a `match`, variant match or reflect match: that match.
    Arm(&'a Expr),
    /// The index of a `for` or `par`.
    Index,
}

/// A parameter's value binding.
fn param_binding(p: &Param) -> (&str, Bind<'_>) {
    (p.name.as_str(), Bind::Param(p))
}

/// The value bindings of some bodies (each a block under the parameters it binds) and the one
/// each name resolves to: its innermost binding in scope, so a binder that shadows a name is a
/// binding of its own, whatever its spelling (decision 3853). A name no value binder binds is
/// an item's, and resolves to none.
pub(super) struct Bindings<'a> {
    /// Every value binding, in walk order, with its name: the parameters a body binds first, a
    /// `let` after its initialiser, an arm's binders before its body.
    binders: Vec<(&'a str, Bind<'a>)>,
    /// The binding each `Var` and each call of a local names, by expression.
    uses: HashMap<ExprId, usize>,
    /// The bindings in scope, innermost last.
    scope: Vec<usize>,
}

impl<'a> Bindings<'a> {
    pub(super) fn of(bodies: &[(&'a [Param], &'a Block)]) -> Self {
        let mut r = Bindings {
            binders: Vec::new(),
            uses: HashMap::new(),
            scope: Vec::new(),
        };
        for (params, body) in bodies {
            r.under(params.iter().map(param_binding), |r| r.block(body));
        }
        r
    }
    /// How many value bindings there are.
    pub(super) fn len(&self) -> usize {
        self.binders.len()
    }
    /// What makes binding `i`, by its index in walk order.
    pub(super) fn binding(&self, i: usize) -> Bind<'a> {
        self.binders[i].1
    }

    /// The binding `e`, a `Var` or a call, names, if a value binder binds it.
    pub(super) fn get(&self, e: &Expr) -> Option<usize> {
        self.uses.get(&e.id).copied()
    }

    /// Whether binding `i` holds a closure or callback: a parameter of `fn` type, or a `let`
    /// whose initialiser evaluates to one.
    fn callback(&self, i: usize) -> bool {
        match self.binders[i].1 {
            Bind::Param(p) => matches!(p.ty, Ty::Fn(_)),
            Bind::Let(init) => self.closure_valued(init),
            Bind::Arm(_) | Bind::Index => false,
        }
    }

    /// Whether `e` evaluates to a closure or callback.
    fn closure_valued(&self, e: &Expr) -> bool {
        let ends = |b: &Block| b.tail.as_ref().is_some_and(|t| self.closure_valued(t));
        match &e.kind {
            ExprKind::Closure { .. } => true,
            ExprKind::Var(_) => self.get(e).is_some_and(|i| self.callback(i)),
            ExprKind::Block(b)
            | ExprKind::Shield(b)
            | ExprKind::Unsafe(b)
            | ExprKind::Within(_, b)
            | ExprKind::With { body: b, .. }
            | ExprKind::WithCanon { body: b, .. }
            | ExprKind::Activate { body: b, .. } => ends(b),
            ExprKind::If(_, t, el) => ends(t) && ends(el),
            _ => false,
        }
    }

    fn under(
        &mut self,
        binds: impl Iterator<Item = (&'a str, Bind<'a>)>,
        f: impl FnOnce(&mut Self),
    ) {
        let n = self.scope.len();
        for b in binds {
            self.bind(b);
        }
        f(self);
        self.scope.truncate(n);
    }

    fn bind(&mut self, b: (&'a str, Bind<'a>)) {
        self.scope.push(self.binders.len());
        self.binders.push(b);
    }

    fn block(&mut self, b: &'a Block) {
        let n = self.scope.len();
        for s in &b.stmts {
            match s {
                Stmt::Let { name, init, .. } => {
                    self.expr(init);
                    self.bind((name, Bind::Let(init)));
                }
                Stmt::Expr(e) => self.expr(e),
            }
        }
        if let Some(t) = &b.tail {
            self.expr(t);
        }
        self.scope.truncate(n);
    }

    fn expr(&mut self, e: &'a Expr) {
        let arm = |x: &'a String| (x.as_str(), Bind::Arm(e));
        match &e.kind {
            ExprKind::Var(x) | ExprKind::Call { callee: x, .. } => {
                let found = (self.scope.iter().rev()).find(|&&i| self.binders[i].0 == x);
                if let Some(&i) = found {
                    self.uses.insert(e.id, i);
                }
            }
            ExprKind::Closure { params, body, .. } => {
                return self.under(params.iter().map(param_binding), |w| w.block(body));
            }
            ExprKind::Match {
                scrutinee, arms, ..
            } => {
                self.expr(scrutinee);
                for a in arms {
                    let binds = (a.pats.iter()).flat_map(|v| v.binders.iter().map(|(x, _)| arm(x)));
                    self.under(binds, |w| w.expr(&a.body));
                }
                return;
            }
            // The index is bound in the body alone, after the bounds or width.
            ExprKind::For { var, .. } | ExprKind::Par { var, .. } => {
                Child::Expr(e).children(|c| match c {
                    Child::Expr(x) => self.expr(x),
                    Child::Block(b) => {
                        self.under([(var.as_str(), Bind::Index)].into_iter(), |w| w.block(b))
                    }
                });
                return;
            }
            ExprKind::VariantMatch {
                scrutinee,
                binder,
                then,
                otherwise,
                ..
            } => {
                self.expr(scrutinee);
                self.under(binder.iter().map(|(x, _)| arm(x)), |w| w.expr(then));
                return self.expr(otherwise);
            }
            ExprKind::ReflectMatch {
                scrutinee,
                binder,
                arm: body,
                ..
            } => {
                self.expr(scrutinee);
                return self.under(binder.iter().map(|(x, _)| arm(x)), |w| w.expr(body));
            }
            _ => {}
        }
        Child::Expr(e).children(|c| match c {
            Child::Expr(x) => self.expr(x),
            Child::Block(b) => self.block(b),
        });
    }
}

/// The first expression of `b` in walk order, at any depth (closures included), that
/// satisfies `p`.
pub(super) fn find_expr(b: &Block, p: impl Fn(&Expr) -> bool) -> Option<&Expr> {
    let found = try_nodes(b, &mut |n| match n {
        Node::Expr(e) if p(e) => ControlFlow::Break(e),
        Node::Expr(_) | Node::Let(..) => ControlFlow::Continue(()),
    });
    found.break_value()
}

/// Whether some expression of `b`, at any depth (closures included), satisfies `p`.
pub fn any_expr(b: &Block, p: impl Fn(&Expr) -> bool) -> bool {
    find_expr(b, p).is_some()
}

/// The drives of clause body `b` (`resume`s and `cancel`s) in tail position and outside closures
/// (R-FrameAlloc clause 7): the body's value through blocks, `shield`, `if` and `match` arms,
/// and the operand of a `return`. Such a drive needs no frame of the clause past it, so the
/// native lowering returns each to its delimiter's trampoline.
pub fn tail_drives(b: &Block) -> HashSet<ExprId> {
    drive_positions(b).0
}

/// `b`'s tail drives (`tail_drives`), and every expression inside a closure of `b`.
pub(super) fn drive_positions(b: &Block) -> (HashSet<ExprId>, HashSet<ExprId>) {
    fn tails(b: &Block, out: &mut HashSet<ExprId>) {
        if let Some(t) = &b.tail {
            tail(t, out);
        }
    }
    fn tail(e: &Expr, out: &mut HashSet<ExprId>) {
        match &e.kind {
            ExprKind::Resume(..) | ExprKind::Cancel(_) => {
                out.insert(e.id);
            }
            ExprKind::Block(b)
            | ExprKind::Shield(b)
            | ExprKind::Unsafe(b)
            | ExprKind::Within(_, b) => tails(b, out),
            ExprKind::If(_, a, b) => {
                tails(a, out);
                tails(b, out);
            }
            ExprKind::Match { arms, .. } => arms.iter().for_each(|a| tail(&a.body, out)),
            ExprKind::VariantMatch {
                then, otherwise, ..
            } => {
                tail(then, out);
                tail(otherwise, out);
            }
            _ => {}
        }
    }
    let mut in_closure = HashSet::new();
    let mut ok = HashSet::new();
    tails(b, &mut ok);
    walk_block(b, &mut |e| match &e.kind {
        ExprKind::Closure { body, moves, .. } => {
            let guards = moves.iter().filter_map(|m| match &m.guard {
                Some(Guard::Block(g)) => Some(g),
                _ => None,
            });
            for b in guards.chain([body]) {
                walk_block(b, &mut |c| {
                    in_closure.insert(c.id);
                });
            }
        }
        // Every `return`'s operand is the clause's value, wherever the `return` is.
        ExprKind::Return(Some(x)) => tail(x, &mut ok),
        _ => {}
    });
    ok.retain(|id| !in_closure.contains(id));
    (ok, in_closure)
}

/// Whether suspending clause `cl` may give its `with` a value of its own rather than the resumed
/// body's: it names its continuation other than to `resume` it (a `cancel`, a `push`, a store),
/// so the `with` of a `!` body still has a value (R-Clause clause 11). Syntactic, for the lowering.
pub fn clause_may_answer(cl: &Clause) -> bool {
    let Some(k) = &cl.cont else { return false };
    let mut named = false;
    walk_block(&cl.body, &mut |e| {
        named |= matches!(&e.kind, ExprKind::Cancel(n) | ExprKind::Var(n) if n == k);
    });
    named
}

/// The drives of clause body `b` that `pick` selects outside its tail position and outside
/// closures (R-FrameAlloc clauses 6 and 8).
fn non_tail_drives(b: &Block, pick: fn(&ExprKind) -> bool) -> Vec<Span> {
    let (ok, in_closure) = drive_positions(b);
    let mut out = Vec::new();
    walk_block(b, &mut |e| {
        if pick(&e.kind) && !ok.contains(&e.id) && !in_closure.contains(&e.id) {
            out.push(e.span);
        }
    });
    out
}

pub(super) fn non_tail_resumes(b: &Block) -> Vec<Span> {
    non_tail_drives(b, |k| matches!(k, ExprKind::Resume(..)))
}

pub(super) fn non_tail_cancels(b: &Block) -> Vec<Span> {
    non_tail_drives(b, |k| matches!(k, ExprKind::Cancel(_)))
}

/// Whether what a `resume` of clause `cl` gives may be taken for the answer of a body that was
/// cancelled (R-Clause clause 13): one outside its tail position is, by the clause. One in it
/// answers to what drives the clause, which is the `cancel` unwinding the body, unless the
/// clause has itself run one to its end and resumes another continuation than its own `k`.
pub(super) fn answers_with_resume(cl: &Clause) -> bool {
    let cancels = || any_expr(&cl.body, |e| matches!(e.kind, ExprKind::Cancel(_)));
    !non_tail_resumes(&cl.body).is_empty()
        || cancels() && {
            let mut other = false;
            walk_scoped(&cl.body, &mut |e, scope| {
                if let ExprKind::Resume(k, _) = &e.kind {
                    other |= cl.cont.as_ref() != Some(k) || binder(scope, k).is_some();
                }
            });
            other
        }
}

/// Whether `b`, a clause body, resumes or cancels outside its tail position (R-FrameAlloc
/// clauses 6, 8): a drive whose loop may run the handler's clauses again above its frame.
pub fn drives_outside_tail(b: &Block) -> bool {
    !(non_tail_resumes(b).is_empty() && non_tail_cancels(b).is_empty())
}

/// Whether code of `h` runs where an exit or an abort leaves its `with` before the body's end:
/// `finally`, or what encloses a clause's `resume` or `cancel` (a guard, a `with`, an activation),
/// which the unwind of the body runs. The rest of the clause is skipped (R-With clause 16).
pub fn reads_at_exit(h: &HandlerDecl) -> bool {
    h.finally.is_some() || h.clauses.iter().any(|cl| drives_covered(&cl.body))
}

/// Whether a `resume` or `cancel` of clause body `b` is inside code that runs where it unwinds.
fn drives_covered(b: &Block) -> bool {
    let drives = |b: &Block| {
        any_expr(b, |e| {
            matches!(e.kind, ExprKind::Resume(..) | ExprKind::Cancel(_))
        })
    };
    any_expr(b, |e| match &e.kind {
        ExprKind::OnAbort(x, _) => {
            matches!(x.kind, ExprKind::Resume(..) | ExprKind::Cancel(_)) || {
                let mut found = false;
                Child::Expr(x).children(|c| found |= drives_in(c));
                found
            }
        }
        ExprKind::With { body, .. }
        | ExprKind::WithCanon { body, .. }
        | ExprKind::Activate { body, .. }
        | ExprKind::Closure { body, .. } => drives(body),
        ExprKind::Par { .. } | ExprKind::Dyn { .. } => {
            let mut found = false;
            Child::Expr(e).children(|c| found |= drives_in(c));
            found
        }
        _ => false,
    })
}

/// Whether `n` resumes or cancels, anywhere in it.
fn drives_in(n: Child<'_>) -> bool {
    let mut found = matches!(n, Child::Expr(e)
        if matches!(e.kind, ExprKind::Resume(..) | ExprKind::Cancel(_)));
    n.children(|c| found = found || drives_in(c));
    found
}

/// Whether each clause of `h` leaves the `with`'s value to its body, whatever the value's type:
/// it returns to its perform site, or its value is a tail `resume`'s. Syntactic, for the lowering.
pub fn passes_answer(h: &HandlerDecl) -> bool {
    h.clauses.iter().all(|cl| match cl.kind {
        Kind::Tail | Kind::Terminal => true,
        Kind::Fallible => !any_expr(&cl.body, |e| matches!(e.kind, ExprKind::Abort(_))),
        Kind::Once | Kind::Linear => {
            !clause_may_answer(cl) && !drives_outside_tail(&cl.body) && writes_resume(&cl.body)
        }
        Kind::Raise => false,
    })
}

/// Lowering needs checked types in these handlers or in the code only their checks reach.
/// An edit can change this without changing the handler's summary (`reach_canons`).
pub(super) fn canon_needs_check(h: &HandlerDecl) -> bool {
    h.clauses
        .iter()
        .map(|c| &c.body)
        .chain(&h.finally)
        .any(|b| {
            any_expr(b, |e| {
                matches!(
                    e.kind,
                    ExprKind::With { .. }
                        | ExprKind::WithCanon { .. }
                        | ExprKind::Loop(..)
                        | ExprKind::Call { .. }
                )
            })
        })
}

/// What a `with` of `h` reads of its clause bodies' syntax beside its `WithFacts`: per clause,
/// whether it writes `resume` (`moves_body`, read by `site_precheck` and `sig_why`), whether
/// it drives outside its tail position (`Index::handler_frames`, `runs_at_exit`) and under code
/// an unwind runs (`reads_at_exit`), and the
/// capabilities a suspending one performs on (every name; no check reads them since decision
/// 13500, only the memo's comparison). The memo keys every check reading `h` on it
/// as on a declaration (`memo::same_handler`): a clause edit changing it changes what each
/// `with` of `h` finds, whatever the handler's summary (decision 9997).
pub(super) fn with_syntax(h: &HandlerDecl) -> Vec<(bool, [bool; 2], BTreeSet<&str>)> {
    (h.clauses.iter())
        .map(|cl| {
            let mut performs = BTreeSet::new();
            if cl.kind.suspends() {
                walk_block(&cl.body, &mut |e| {
                    if let ExprKind::Perform { cap, .. } = &e.kind {
                        performs.insert(cap.as_str());
                    }
                });
            }
            (
                writes_resume(&cl.body),
                [drives_outside_tail(&cl.body), drives_covered(&cl.body)],
                performs,
            )
        })
        .collect()
}

/// Whether the loop labelled `label` with body `b` may run it a second time: a `continue` is of
/// this loop, or a path reaches the body's end (R-NoAmbient clause 4). Syntactic: a path ends
/// before it at a `break`, `continue`, `return` or `abort`, in the last statement or the tail,
/// and in every branch of an `if`, a `match` or a block there.
pub(super) fn comes_round(label: Option<&str>, b: &Block) -> bool {
    fn leaves(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Break(..)
            | ExprKind::Continue(_)
            | ExprKind::Return(_)
            | ExprKind::Abort(_) => true,
            ExprKind::Block(b) => ends(b),
            ExprKind::If(_, t, f) => ends(t) && ends(f),
            ExprKind::Match { arms, .. } => {
                !arms.is_empty() && arms.iter().all(|a| leaves(&a.body))
            }
            _ => false,
        }
    }
    fn ends(b: &Block) -> bool {
        match (&b.tail, b.stmts.last()) {
            (Some(t), _) => leaves(t),
            (None, Some(Stmt::Expr(e))) => leaves(e),
            _ => false,
        }
    }
    /// Whether `n` holds a `continue` of the loop: `own`, no loop of `n` is around it, and
    /// `named`, none has its label.
    fn continues(n: Child<'_>, label: Option<&str>, own: bool, named: bool) -> bool {
        let (mut own, mut named) = (own, named);
        if let Child::Expr(e) = n {
            match &e.kind {
                ExprKind::Continue(None) => return own,
                ExprKind::Continue(l) => return named && l.as_deref() == label,
                ExprKind::Closure { .. } => return false,
                ExprKind::Loop(l, _) | ExprKind::For { label: l, .. } => {
                    own = false;
                    named &= l.is_none() || l.as_deref() != label;
                }
                ExprKind::FieldLoop { .. } => own = false,
                _ => {}
            }
        }
        let mut any = false;
        n.children(|c| any |= continues(c, label, own, named));
        any
    }
    !ends(b) || continues(Child::Block(b), label, true, true)
}

/// Whether `b` writes `resume`: its check takes the resumed body's edges (`check_resume`).
pub(super) fn writes_resume(b: &Block) -> bool {
    any_expr(b, |e| matches!(e.kind, ExprKind::Resume(..)))
}

/// Whether the body `b` of a `with` binding `cap` may suspend on it at most once: it names
/// `cap` in one expression, a perform, outside every `loop` and closure (R-FrameAlloc clause
/// 6, R-Migrate clause 2). Then no clause run nests above a driving one: only the `with`'s
/// own loop runs a clause. Syntactic, so any other mention (a capability argument, a perform
/// that may run again) says it may suspend more often.
pub(super) fn suspends_once(b: &Block, cap: &str) -> bool {
    let names = |e: &Expr| names_of(e).contains(cap);
    let mut sites = Vec::new();
    walk_block(b, &mut |e| {
        if names(e) {
            sites.push(e);
        }
    });
    let repeats = |e: &Expr| match &e.kind {
        ExprKind::Loop(_, body) | ExprKind::Closure { body, .. } => any_expr(body, names),
        _ => false,
    };
    match sites[..] {
        [] => true,
        [e] => matches!(e.kind, ExprKind::Perform { .. }) && !any_expr(b, repeats),
        _ => false,
    }
}

fn cap_arg_names<'a>(caps: &'a [CapArg], out: &mut HashSet<&'a str>) {
    for c in caps {
        let (CapArgKind::Name(n) | CapArgKind::Region(n, _)) = &c.kind;
        out.insert(n);
    }
}

/// The names block `b` takes from the scope around it, with `binders` (a closure's parameters)
/// in scope over it: each name it mentions as `names_at` counts them (variables, capabilities,
/// region owners, `self`) where no binder of its own is in scope. A use before the block's own
/// binding of the name reads the outer one (`let x = x + 1`); a binder in a nested block, closure,
/// arm, loop, `par`, `with` or `match` hides the name to its scope alone, so the
/// answer does not depend on how an inner binder is spelled (`tests/metamorphic.rs`). Type
/// binders (`comptime for`, a reflected variant) and labels are no values (W-Name clause 5).
pub fn free_names<'a>(
    binders: impl IntoIterator<Item = &'a str>,
    b: &'a Block,
) -> HashSet<&'a str> {
    let mut f = Free::over(binders);
    f.block(b);
    f.out
}

/// `free_names` of expression `e`: a closure literal's are its `move(…)` list's names and its
/// start guards', with what its body takes from outside its parameters.
pub fn free_names_of(e: &Expr) -> HashSet<&str> {
    let mut f = Free::new(None);
    f.expr(e);
    f.out
}

/// The places block `b` (`binders` in scope over it) assigns or borrows `&mut` that it takes
/// from outside it (`free_names`): a place rooted at a binder of its own is its own storage.
pub(super) fn free_writes<'a>(
    binders: impl IntoIterator<Item = &'a str>,
    b: &'a Block,
) -> Vec<&'a Expr> {
    let mut f = Free::over(binders);
    f.block(b);
    f.writes
}

/// Whether block `b` (`binders` in scope over it) names the outer local `x` only as the base of
/// a place it reads or lends shared: never whole, never written or lent `&mut` below. A binder of
/// its own of that name counts as `x`.
pub(super) fn reads_through<'a>(
    binders: impl IntoIterator<Item = &'a str>,
    b: &'a Block,
    x: &str,
) -> bool {
    let (mut based, mut named) = (0usize, 0usize);
    let mut at = HashSet::new();
    walk_block(b, &mut |e| {
        match &e.kind {
            ExprKind::Var(n) => named += usize::from(n == x),
            ExprKind::Field(i, _) | ExprKind::Deref(i, _) => {
                based += usize::from(matches!(&i.kind, ExprKind::Var(n) if n == x));
            }
            // A `move(…)` list, a guard: any other mention is a whole one.
            _ => {}
        }
        if !matches!(e.kind, ExprKind::Var(_)) {
            at.clear();
            names_at(e, &mut at);
            named += usize::from(at.contains(x));
        }
    });
    based == named && !(free_writes(binders, b).into_iter()).any(|p| place_root(p) == Some(x))
}

/// `free_writes` of expression `e` (`free_names_of`).
pub(super) fn free_writes_of(e: &Expr) -> Vec<&Expr> {
    let mut f = Free::new(None);
    f.expr(e);
    f.writes
}

/// The name a place is rooted at, through fields and dereferences; `None` for a temporary's.
pub(super) fn place_root(p: &Expr) -> Option<&str> {
    match &p.kind {
        ExprKind::Var(x) => Some(x),
        ExprKind::Field(b, _) | ExprKind::ReflectField(b, _) | ExprKind::Deref(b, _) => {
            place_root(b)
        }
        _ => None,
    }
}

/// `free_names` of `with` body `b`, memoised in `memo` per `with` body, its own and each nested
/// one's, so a nest of `n` `with`s is walked once, not once per level (the native lowering's
/// capability pruning).
pub fn with_free_names<'a>(b: &'a Block, memo: &mut FreeMemo<'a>) -> Rc<HashSet<&'a str>> {
    if let Some(s) = memo.get(&std::ptr::from_ref(b)) {
        return s.clone();
    }
    let mut f = Free::new(Some(memo));
    f.block(b);
    let s = Rc::new(f.out);
    memo.insert(std::ptr::from_ref(b), s.clone());
    s
}

/// `with_free_names`' memo: each `with` body's free names, by the body.
pub type FreeMemo<'a> = HashMap<*const Block, Rc<HashSet<&'a str>>>;

/// The binders in scope at a point of a walk (`walk_scoped`), innermost last: each name, with
/// the expression that binds it when it binds a capability (a `with`, `with canon` or
/// closure literal).
pub(super) type Binders<'a> = [(&'a str, Option<&'a Expr>)];

/// The innermost binder of `n` in `scope`: `Some(None)` for a value binder.
pub(super) fn binder<'a>(scope: &Binders<'a>, n: &str) -> Option<Option<&'a Expr>> {
    scope.iter().rev().find(|(b, _)| *b == n).map(|(_, e)| *e)
}

/// `walk_scoped`'s visitor: each expression, with the binders in scope there.
type Visit<'a, 'm> = &'m mut dyn FnMut(&'a Expr, &Binders<'a>);

/// Walks block `b`, calling `f` at each expression with the binders `b` has in scope there
/// (`Binders`), as `free_names` scopes them: a name among them is `b`'s own there.
pub(super) fn walk_scoped<'a>(b: &'a Block, f: Visit<'a, '_>) {
    let mut w = Free::visiting(f);
    w.block(b);
}

/// The walk of `free_names`, `free_writes` and `walk_scoped`.
struct Free<'a, 'm> {
    bound: Vec<(&'a str, Option<&'a Expr>)>,
    out: HashSet<&'a str>,
    /// The places written outside the walked code (`free_writes`).
    writes: Vec<&'a Expr>,
    /// The names one expression mentions itself, reused.
    at: HashSet<&'a str>,
    memo: Option<&'m mut FreeMemo<'a>>,
    /// `walk_scoped`'s visitor, which collects instead of `out` and `writes`.
    visit: Option<Visit<'a, 'm>>,
}

impl<'a, 'm> Free<'a, 'm> {
    fn new(memo: Option<&'m mut FreeMemo<'a>>) -> Self {
        Free {
            bound: Vec::new(),
            out: HashSet::new(),
            writes: Vec::new(),
            at: HashSet::new(),
            memo,
            visit: None,
        }
    }
    /// A walk with `binders` (values) in scope over the walked code.
    fn over(binders: impl IntoIterator<Item = &'a str>) -> Self {
        let mut f = Free::new(None);
        f.bound.extend(binders.into_iter().map(|n| (n, None)));
        f
    }
    /// `walk_scoped`'s walk, calling `visit` at each expression.
    fn visiting(visit: Visit<'a, 'm>) -> Self {
        Free {
            visit: Some(visit),
            ..Free::new(None)
        }
    }

    fn binds(&self, n: &str) -> bool {
        binder(&self.bound, n).is_some()
    }

    fn take(&mut self, n: &'a str) {
        if !self.binds(n) {
            self.out.insert(n);
        }
    }

    /// `node` with `binders` in scope, which `by` binds if they are capabilities, ending with it.
    fn under(
        &mut self,
        binders: impl IntoIterator<Item = &'a str>,
        by: Option<&'a Expr>,
        node: Child<'a>,
    ) {
        let mark = self.bound.len();
        self.bound.extend(binders.into_iter().map(|n| (n, by)));
        match node {
            Child::Expr(e) => self.expr(e),
            Child::Block(b) => self.block(b),
        }
        self.bound.truncate(mark);
    }

    fn block(&mut self, b: &'a Block) {
        let mark = self.bound.len();
        for s in &b.stmts {
            match s {
                Stmt::Let { name, init, .. } => {
                    self.expr(init);
                    self.bound.push((name, None));
                }
                Stmt::Expr(e) => self.expr(e),
            }
        }
        if let Some(t) = &b.tail {
            self.expr(t);
        }
        self.bound.truncate(mark);
    }

    fn expr(&mut self, e: &'a Expr) {
        if let Some(v) = self.visit.as_deref_mut() {
            v(e, &self.bound);
        } else {
            let mut at = std::mem::take(&mut self.at);
            names_at(e, &mut at);
            for n in at.drain() {
                self.take(n);
            }
            self.at = at;
            // A `match &mut p` lends `p` to its binders as a borrow does.
            if let ExprKind::Assign(p, _)
            | ExprKind::Borrow(Mutability::Mut, p)
            | ExprKind::Match {
                mode: MatchMode::Borrow(Mutability::Mut),
                scrutinee: p,
                ..
            }
            | ExprKind::VariantMatch {
                mutability: Mutability::Mut,
                scrutinee: p,
                ..
            }
            | ExprKind::ReflectMatch {
                mutability: Mutability::Mut,
                scrutinee: p,
                ..
            } = &e.kind
                && place_root(p).is_none_or(|x| !self.binds(x))
            {
                self.writes.push(p);
            }
        }
        let arm = |(x, _): &'a (String, Span)| x.as_str();
        match &e.kind {
            ExprKind::With {
                cap, args, body, ..
            } if self.memo.is_some() => {
                args.iter().for_each(|x| self.expr(x));
                let memo = self.memo.as_deref_mut().expect("a memo");
                let inner = with_free_names(body, memo);
                for &n in inner.iter().filter(|&&n| n != cap) {
                    self.take(n);
                }
            }
            // Each binds its name over its block alone, after its operands.
            ExprKind::With { cap, .. }
            | ExprKind::WithCanon { cap, .. }
            | ExprKind::Par { var: cap, .. }
            | ExprKind::For { var: cap, .. } => {
                let by = !matches!(e.kind, ExprKind::Par { .. } | ExprKind::For { .. });
                Child::Expr(e).children(|c| match c {
                    Child::Expr(x) => self.expr(x),
                    Child::Block(b) => self.under([cap.as_str()], by.then_some(e), Child::Block(b)),
                })
            }
            ExprKind::Closure {
                rparams,
                caps,
                params,
                body,
                ..
            } => {
                // A start guard runs where the task starts, under none of its parameters.
                Child::Expr(e).children(|c| match c {
                    Child::Block(b) if std::ptr::eq(b, body) => {
                        let names = (rparams.iter().map(String::as_str))
                            .chain(caps.iter().map(|c| c.name.as_str()))
                            .chain(params.iter().map(|p| p.name.as_str()));
                        self.under(names, Some(e), Child::Block(b))
                    }
                    Child::Block(b) => self.block(b),
                    Child::Expr(x) => self.expr(x),
                })
            }
            ExprKind::Match {
                scrutinee, arms, ..
            } => {
                self.expr(scrutinee);
                for a in arms {
                    let binders = a.pats.iter().flat_map(|v| v.binders.iter().map(arm));
                    self.under(binders, None, Child::Expr(&a.body));
                }
            }
            ExprKind::VariantMatch {
                scrutinee,
                binder,
                then,
                otherwise,
                ..
            } => {
                self.expr(scrutinee);
                self.under(binder.iter().map(arm), None, Child::Expr(then));
                self.expr(otherwise);
            }
            ExprKind::ReflectMatch {
                scrutinee,
                binder,
                arm: body,
                ..
            } => {
                self.expr(scrutinee);
                self.under(binder.iter().map(arm), None, Child::Expr(body));
            }
            _ => Child::Expr(e).children(|c| match c {
                Child::Expr(x) => self.expr(x),
                Child::Block(b) => self.block(b),
            }),
        }
    }
}

/// The names expression `x` mentions itself (`names_at`).
pub(super) fn names_of(x: &Expr) -> HashSet<&str> {
    let mut out = HashSet::new();
    names_at(x, &mut out);
    out
}

/// The names expression `x` mentions itself, not through its operands (`free_names`).
pub(super) fn names_at<'a>(x: &'a Expr, out: &mut HashSet<&'a str>) {
    match &x.kind {
        ExprKind::Var(n)
        | ExprKind::Discard(n)
        | ExprKind::Forget(n)
        | ExprKind::Cancel(n)
        | ExprKind::Resume(n, _) => {
            out.insert(n.as_str());
        }
        ExprKind::Destroy { caps, var } => {
            out.insert(var);
            if let Some(c) = caps {
                cap_arg_names(c, out);
            }
        }
        ExprKind::Call { callee, caps, .. } => {
            out.insert(callee);
            cap_arg_names(caps, out);
        }
        ExprKind::Perform { cap, .. } | ExprKind::Par { cap, .. } => {
            out.insert(cap);
        }
        ExprKind::With { caps, .. } | ExprKind::WithCanon { caps, .. } => cap_arg_names(caps, out),
        ExprKind::New { cap, .. } | ExprKind::Dyn { cap, .. } => {
            cap_arg_names(std::slice::from_ref(cap), out)
        }
        ExprKind::Deref(_, caps) => cap_arg_names(caps, out),
        ExprKind::Activate { region, .. } => {
            out.insert(region);
        }
        ExprKind::OnAbort(_, Guard::Canonical(v, _)) => {
            out.insert(v);
        }
        // A `move(…)` list names the locals it moves, and a canonical guard's value.
        ExprKind::Closure { moves, .. } => {
            for m in moves {
                out.insert(&m.name);
                if let Some(Guard::Canonical(v, _)) = &m.guard {
                    out.insert(v);
                }
            }
        }
        _ => {}
    }
}

/// The names block `b` only assigns before reading them: each whose first mention in
/// evaluation order is the target of a whole assignment `x = e` that always runs (a statement
/// or tail of `b` or of a block nested there as one), `e` (evaluated first) not naming it. A
/// mention anywhere else (a branch, a loop body, a closure, a `let` initialiser) is a read,
/// and a `let` binding the name first leaves it out, since a later `x =` may be the binding's.
pub(super) fn assigned_first(b: &Block) -> HashSet<&str> {
    fn block<'a>(b: &'a Block, seen: &mut HashSet<&'a str>, out: &mut HashSet<&'a str>) {
        for s in &b.stmts {
            match s {
                Stmt::Let { name, init, .. } => {
                    reads(init, seen);
                    seen.insert(name);
                }
                Stmt::Expr(e) => stmt(e, seen, out),
            }
        }
        if let Some(t) = &b.tail {
            stmt(t, seen, out);
        }
    }
    fn stmt<'a>(e: &'a Expr, seen: &mut HashSet<&'a str>, out: &mut HashSet<&'a str>) {
        match &e.kind {
            ExprKind::Block(b) => block(b, seen, out),
            ExprKind::Assign(place, rhs) if let ExprKind::Var(x) = &place.kind => {
                reads(rhs, seen);
                if seen.insert(x) {
                    out.insert(x);
                }
            }
            _ => reads(e, seen),
        }
    }
    fn reads<'a>(e: &'a Expr, seen: &mut HashSet<&'a str>) {
        let ControlFlow::Continue(()) = try_expr(e, &mut |n| {
            if let Node::Expr(x) = n {
                names_at(x, seen);
            }
            ControlFlow::<std::convert::Infallible>::Continue(())
        });
    }
    let (mut seen, mut out) = (HashSet::new(), HashSet::new());
    block(b, &mut seen, &mut out);
    out
}

/// The namespace a binder declares its name in (W-Name). Region binders are values': a written
/// region name resolves to an owner local or a region binder alike (decision 240).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Ns {
    Value,
    Cap,
    Type,
}

impl fmt::Display for Ns {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Ns::Value => "value or region",
            Ns::Cap => "capability",
            Ns::Type => "type parameter",
        })
    }
}

/// A binder's name, where it is written, and its namespace.
pub(super) type Binder<'a> = (&'a str, Span, Ns);

/// Every binder of `b`, at any depth (closures included).
pub(super) fn binders_in_block<'a>(b: &'a Block, out: &mut Vec<Binder<'a>>) {
    walk_nodes(b, &mut |n| match n {
        Node::Let(x, span, ..) => out.push((x, span, Ns::Value)),
        Node::Expr(e) => match &e.kind {
            ExprKind::With { cap, .. } => out.push((cap, e.span, Ns::Cap)),
            ExprKind::Par { var, .. } => out.push((var, e.span, Ns::Value)),
            ExprKind::For { var, var_span, .. } => out.push((var, *var_span, Ns::Value)),
            ExprKind::Closure {
                rparams,
                caps,
                params,
                ..
            } => {
                out.extend(rparams.iter().map(|r| (r.as_str(), e.span, Ns::Value)));
                out.extend(caps.iter().map(|c| (c.name.as_str(), c.span, Ns::Cap)));
                out.extend(params.iter().map(|p| (p.name.as_str(), p.span, Ns::Value)));
            }
            ExprKind::Match { arms, .. } => {
                for v in arms.iter().flat_map(|a| &a.pats) {
                    out.extend(v.binders.iter().map(|(x, s)| (x.as_str(), *s, Ns::Value)));
                }
            }
            ExprKind::WithCanon { cap, .. } => out.push((cap, e.span, Ns::Cap)),
            ExprKind::FieldLoop { var, var_span, .. } => out.push((var, *var_span, Ns::Type)),
            ExprKind::ReflectLit {
                clause:
                    Some(FieldClause {
                        field, field_span, ..
                    }),
                ..
            } => out.push((field, *field_span, Ns::Type)),
            ExprKind::VariantMatch {
                binder: Some((p, s)),
                ..
            } => out.push((p, *s, Ns::Value)),
            ExprKind::ReflectMatch {
                variant,
                variant_span,
                binder,
                ..
            } => {
                out.push((variant, *variant_span, Ns::Type));
                if let Some((p, s)) = binder {
                    out.push((p, *s, Ns::Value));
                }
            }
            _ => {}
        },
    });
}

/// Fields of `self` that a block names (`self.f…`).
pub(super) fn self_fields_named(b: &Block) -> BTreeSet<String> {
    self_named(b).map(|(fields, _)| fields).unwrap_or_default()
}

/// How a block names `self`: the fields its `self.f…` paths start with, and whether it also
/// uses `self` whole (other than as the base of such a path); `None` if it never names `self`.
pub(super) fn self_named(b: &Block) -> Option<(BTreeSet<String>, bool)> {
    let (mut fields, mut bases, mut uses) = (BTreeSet::new(), 0, 0);
    walk_block(b, &mut |e| {
        if let Some(f) = self_field(e) {
            fields.insert(f.to_string());
            bases += 1;
        } else if matches!(&e.kind, ExprKind::Var(x) if x == "self") {
            uses += 1;
        }
    });
    // The walk visits each `self.f`'s base `self` too, which `uses` counts.
    (uses > 0).then_some((fields, uses > bases))
}

/// `self.f` → `f`.
pub(super) fn self_field(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Field(b, f) if matches!(&b.kind, ExprKind::Var(x) if x == "self") => Some(f),
        _ => None,
    }
}

/// `self.f`, `self.f.g`, …: a path into `self` that reaches through no deref, with `f`.
pub(super) fn self_field_path(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Field(b, _) => self_field(e).or_else(|| self_field_path(b)),
        _ => None,
    }
}

/// The field of `self` a path lies in, through fields and every deref: what the path reaches
/// is what that field carries, however many borrows deep (`Ctx::self_backs`, `may_carry`).
pub(super) fn self_root_field(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Field(b, _) | ExprKind::ReflectField(b, _) | ExprKind::Deref(b, _) => {
            self_field(e).or_else(|| self_root_field(b))
        }
        _ => None,
    }
}

/// A place rooted at `self`, through fields and derefs.
pub(super) fn self_rooted(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Field(b, _) | ExprKind::ReflectField(b, _) | ExprKind::Deref(b, _) => {
            self_rooted(b)
        }
        ExprKind::Var(x) => x == "self",
        _ => false,
    }
}

/// Whether a migration of clause `cl` moves the body's frames (R-Migrate clause 4): it runs while
/// they wait (`over_body`), or, as `finally` may, it resumes a continuation the body parked
/// (a `raise` or `terminal` clause too), which then runs on the thread the clause moved to.
pub(super) fn moves_body(cl: &Clause) -> bool {
    over_body(cl.kind) || writes_resume(&cl.body)
}

/// Whether a clause of kind `k` runs while its performer's frames wait: not `raise` or `terminal`.
pub(super) fn over_body(k: Kind) -> bool {
    !matches!(k, Kind::Raise | Kind::Terminal)
}
