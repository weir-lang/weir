//! Tail-resumptive clauses (core.md §1.3, decision 11020): a `linear` or `once` clause that
//! names its continuation only to resume it in tail position runs where its op is performed, as
//! the `tail` clause R-Conform clause 8 admits for that op would, its `resume k(v)` being the
//! clause's value `v`. Its perform captures nothing, so the performer needs no step function on
//! its account.

use super::*;
use crate::syntax::{ExprId, ReflectQuery};

/// The kind native code lowers each clause at, settled once per program (`ClauseKinds::of`).
pub(super) struct ClauseKinds {
    /// The tail-resumptive clauses whose handlers let them run in place, by address: every
    /// clause lowering meets is one of the program's handlers' (`Index::handler`).
    in_place: HashSet<*const Clause>,
}

impl ClauseKinds {
    /// The clauses of `idx`'s program that may run in place.
    pub(super) fn of(idx: &Index<'_>) -> Self {
        let prog = idx.program();
        let in_place = (prog.handlers.iter().chain(&prog.canon_bounds))
            .filter(|h| hosts_in_place(idx, h))
            .flat_map(|h| h.clauses.iter().filter(|cl| tail_resumptive(cl)))
            .map(std::ptr::from_ref)
            .collect();
        ClauseKinds { in_place }
    }

    /// Whether clause `cl` may run in place: its perform calls it, and the `resume` of its
    /// continuation is its value.
    pub(super) fn in_place(&self, cl: &Clause) -> bool {
        self.in_place.contains(&std::ptr::from_ref(cl))
    }

    /// The kind clause `cl` is lowered at where it runs in place: `tail` if it may, else its
    /// own.
    pub(super) fn kind(&self, cl: &Clause) -> Kind {
        if self.in_place(cl) {
            Kind::Tail
        } else {
            cl.kind
        }
    }

    /// Whether a clause of `h` suspends the code that performs its op where its tail-resumptive
    /// clauses run in place.
    pub(super) fn suspends(&self, h: &HandlerDecl) -> bool {
        h.clauses.iter().any(|cl| self.kind(cl).suspends())
    }
}

/// Whether handler `h` lets a tail-resumptive clause of its run in place. Not a prelude
/// executor, which may cancel a `once` suspension (`Choice::ExecutorCancel`, a coin natively),
/// nor a task-making one, whose drives step tasks through their headers; nor one with an
/// `Alloc` in Δ_inst where a clause drives its body outside its tail position: each clause run
/// under that drive takes a frame chunk of the `Alloc` (R-FrameAlloc clauses 6, 8; the
/// interpreter's `nested_clause_cap`).
fn hosts_in_place(idx: &Index<'_>, h: &HandlerDecl) -> bool {
    let frames = idx.handler_frames(h);
    let nests = frames.cap.is_some() && frames.runs;
    !(crate::prelude::cancelling_executor(h) || makes_tasks(h) || nests)
}

/// Whether `cl` is tail-resumptive: a clause binding a continuation `k` (a `linear` or `once`
/// one: a `tail` clause binds none, R-Conform clause 8) whose body, closures included, names `k`
/// only as the `resume k(v)`s in its tail position (`tail_resumes`), `v` not naming it, and holds
/// no other `resume` and no `cancel` (`abort` is a `fallible` clause's, W-Abort). The checker
/// leaves such a clause no unwind before its `resume` (R-Linear: `k` is live and unguarded), so
/// on every path that returns it ends in one.
fn tail_resumptive(cl: &Clause) -> bool {
    let Some(k) = cl.cont.as_deref() else {
        return false;
    };
    let mut tails = HashSet::new();
    tail_resumes(&cl.body, &mut tails);
    let mut only_tails = !tails.is_empty();
    crate::check::walk_nodes(&cl.body, &mut |n| match n {
        crate::check::Node::Expr(e) => only_tails &= leaves_k(e, k, &tails),
        crate::check::Node::Let(name, ..) => only_tails &= name != k,
    });
    only_tails
}

/// Whether expression `e` itself (the walk visits its subexpressions) leaves continuation `k`
/// to the `resume`s of `tails`: it cancels nothing, and every name it holds that may be a value
/// or bind one is not `k` but a `resume`'s of `tails`. A binder spelled `k` counts as a use
/// (it shadows `k`), and so do `discard`, `forget` and `destroy` of it, which R-Linear rejects
/// anyway. Every form is listed, so a new one is decided here.
fn leaves_k(e: &Expr, k: &str, tails: &HashSet<ExprId>) -> bool {
    let caps_leave = |caps: &[CapArg]| {
        (caps.iter()).all(|c| match &c.kind {
            CapArgKind::Name(n) | CapArgKind::Region(n, _) => n != k,
        })
    };
    let guard_leaves = |g: &Guard| !matches!(g, Guard::Canonical(x, _) if x == k);
    match &e.kind {
        ExprKind::Resume(j, _) => j == k && tails.contains(&e.id),
        ExprKind::Cancel(_) => false,
        ExprKind::Var(n) | ExprKind::Discard(n) | ExprKind::Forget(n) | ExprKind::Hole(n, _) => {
            n != k
        }
        ExprKind::Destroy { caps, var } => var != k && caps.as_deref().is_none_or(caps_leave),
        ExprKind::Call { callee, caps, .. } => callee != k && caps_leave(caps),
        ExprKind::Perform { cap, .. } => cap != k,
        ExprKind::New { cap, .. } | ExprKind::Dyn { cap, .. } => {
            caps_leave(std::slice::from_ref(cap))
        }
        ExprKind::Deref(_, caps) => caps_leave(caps),
        ExprKind::With { cap, caps, .. } | ExprKind::WithCanon { cap, caps, .. } => {
            cap != k && caps_leave(caps)
        }
        ExprKind::Activate { region, .. } => region != k,
        ExprKind::For { var, .. } | ExprKind::FieldLoop { var, .. } => var != k,
        ExprKind::Par { cap, var, .. } => cap != k && var != k,
        ExprKind::Closure { params, moves, .. } => {
            params.iter().all(|p| p.name != k)
                && (moves.iter()).all(|m| m.name != k && m.guard.as_ref().is_none_or(guard_leaves))
        }
        ExprKind::OnAbort(_, g) => guard_leaves(g),
        ExprKind::Match { arms, .. } => (arms.iter().flat_map(|a| &a.pats))
            .flat_map(|p| &p.binders)
            .all(|(b, _)| b != k),
        ExprKind::VariantMatch { binder, .. } | ExprKind::ReflectMatch { binder, .. } => {
            binder.as_ref().is_none_or(|(b, _)| b != k)
        }
        ExprKind::ReflectField(_, f) => f != k,
        ExprKind::ReflectLit { clause, .. } => clause.as_ref().is_none_or(|c| c.field != k),
        ExprKind::Reflect(q) => match q {
            ReflectQuery::Name(b) | ReflectQuery::Index(b) => b != k,
            ReflectQuery::TypeName(..) => true,
        },
        ExprKind::Unit
        | ExprKind::Int(_)
        | ExprKind::Bool(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_)
        | ExprKind::ByteStr(_)
        | ExprKind::IntLit(..)
        | ExprKind::FloatLit(..)
        | ExprKind::Uninit
        | ExprKind::Const(..)
        | ExprKind::StructLit(..)
        | ExprKind::ArrayLit(_)
        | ExprKind::Field(..)
        | ExprKind::Borrow(..)
        | ExprKind::Assign(..)
        | ExprKind::If(..)
        | ExprKind::Block(_)
        | ExprKind::Shield(_)
        | ExprKind::Within(..)
        | ExprKind::Unsafe(_)
        | ExprKind::Event(_)
        | ExprKind::Loop(..)
        | ExprKind::Binary(..)
        | ExprKind::Abort(_)
        | ExprKind::Return(_)
        | ExprKind::Break(..)
        | ExprKind::Continue(_) => true,
    }
}

/// The `resume`s in `b`'s tail position: its value through blocks and `if` and `match` arms.
/// Not through a `shield`, `within` or `unsafe` block, an `on_abort` or a `return`: the
/// interpreter resumes the body inside what encloses the `resume` (a `shield` marks the body's
/// later suspensions shielded), which the clause run in place has left.
fn tail_resumes(b: &Block, out: &mut HashSet<ExprId>) {
    if let Some(e) = &b.tail {
        tail_resume(e, out);
    }
}

/// `tail_resumes` of an expression in tail position.
fn tail_resume(e: &Expr, out: &mut HashSet<ExprId>) {
    match &e.kind {
        ExprKind::Resume(..) => {
            out.insert(e.id);
        }
        ExprKind::Block(b) => tail_resumes(b, out),
        ExprKind::If(_, a, b) => {
            tail_resumes(a, out);
            tail_resumes(b, out);
        }
        ExprKind::Match { arms, .. } => arms.iter().for_each(|a| tail_resume(&a.body, out)),
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `tail_resumptive` of the one clause of a handler of a `linear` op whose body is `body`,
    /// as parsed: the checker rejects some of these, so the classifier must decide them alone.
    fn in_place(body: &str) -> bool {
        let src = format!(
            "effect E {{ linear op op(x: Int) -> Int; }}\nhandler H for E {{ linear op(x: Int) cont k {{ {body} }} }}\n"
        );
        let an = crate::Analysis::new("t.w", &src);
        let prog = an.program().expect("parses");
        let h = (prog.handlers.iter()).find(|h| h.name == "H").expect("H");
        tail_resumptive(&h.clauses[0])
    }

    #[test]
    fn resume_in_tail_position_only() {
        for body in [
            "resume k(x)",
            "if x > 0 { resume k(x) } else { resume k(0) }",
            "{ let y = x +% 1; resume k(y) }",
            "match x { Full(v) => resume k(v), Empty => resume k(0) }",
        ] {
            assert!(in_place(body), "{body}");
        }
        for (what, body) in [
            ("no resume", "cancel k"),
            ("a resume outside tail position", "let y = resume k(x); y"),
            ("inside a shield", "shield { resume k(x) }"),
            ("`k` in the resumed value", "resume k(f(k))"),
            ("`k` read", "let j = k; resume j(x)"),
            ("discard", "discard k; resume k(x)"),
            ("forget", "forget k; resume k(x)"),
            ("destroy", "destroy k; resume k(x)"),
            ("a `let` shadowing `k`", "let k = 1; resume k(x)"),
            (
                "a closure parameter `k`",
                "let f = |k: Int| -> Int { 1 }; resume k(x)",
            ),
            ("a loop index `k`", "for k in 0..2 { () }; resume k(x)"),
            (
                "a match binder `k`",
                "match x { Full(k) => resume k(x), Empty => resume k(0) }",
            ),
            ("a canonical guard of `k`", "g() on_abort k; resume k(x)"),
            ("a capability argument `k`", "g[k](); resume k(x)"),
        ] {
            assert!(!in_place(body), "{what}: {body}");
        }
    }

    /// Each form that holds a name, once with another name (the clause stays in place) and once
    /// with `k` (it does not), the walk deciding the form itself.
    #[test]
    fn every_named_form_is_decided() {
        for (form, written) in [
            ("a `let`", "let N = 1"),
            ("a read", "let y = N"),
            ("a hole", "let y = ?N"),
            ("discard", "discard N"),
            ("forget", "forget N"),
            ("destroy", "destroy N"),
            ("destroy's capability", "destroy[N] y"),
            ("a callee", "N(1)"),
            ("a capability argument", "g[N](1)"),
            ("a perform", "N.op(1)"),
            ("`new`'s allocator", "let b = new[N] P { a: 1 }"),
            ("`dyn`'s allocator", "let b = dyn[N] || -> Int { 1 }"),
            ("a generation check", "let y = *[N] g"),
            ("a `with` binder", "with N = H { () }"),
            ("a `with` capability", "with h = H[N] { () }"),
            ("a `canon` binder", "with N = canon Q<Int> { () }"),
            ("a `canon` capability", "with h = canon Q<Int>[N] { () }"),
            ("an activation", "with N { () }"),
            ("a loop index", "for N in 0..2 { () }"),
            ("a `par` index", "par[th] N in 0..2 { () }"),
            ("a `par` capability", "par[N] i in 0..2 { () }"),
            ("a closure parameter", "let f = |N: Int| -> Int { 1 }"),
            ("a closure's move", "let f = move(N) || -> Int { 1 }"),
            ("a canonical guard", "g() on_abort N"),
            (
                "a match binder",
                "let y = match x { Full(N) => 1, Empty => 2 }",
            ),
            ("a field loop", "comptime for N in fields<P>() { () }"),
            (
                "a field place",
                "comptime for f in fields<P>() { let y = p.[N]; () }",
            ),
            (
                "a field's name",
                "comptime for N in fields<P>() { let y = N.name; () }",
            ),
            (
                "a field's index",
                "comptime for N in fields<P>() { let y = N.index; () }",
            ),
            ("a field literal", "let y = P { [N]: 0 }"),
            (
                "a variant match binder",
                "comptime for v in variants<P>() { let y = match &p { [v](N) => 1, _ => 2 }; () }",
            ),
            (
                "a reflect match binder",
                "let y = comptime match &p { [v](N) => 1 }",
            ),
        ] {
            let other = format!("{}; resume k(x)", written.replace('N', "z"));
            let named = format!("{}; resume k(x)", written.replace('N', "k"));
            assert!(in_place(&other), "{form}: {other}");
            assert!(!in_place(&named), "{form}: {named}");
        }
    }
}
