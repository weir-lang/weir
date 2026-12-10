//! What R-EntryFact and R-OverflowFact say to do about an operand that is no value of the fact
//! fragment (R-OverflowFact clause 2): one that may wrap, whose trapping form the facts follow;
//! one an `if` above tests as written, whose test therefore gave no fact either, and which a
//! `let` before the `if` names; an integer behind a borrow; a call's result. None of it changes
//! a verdict: it chooses the words and the fix (`Rewrite`).

use super::*;

/// The operand an `if`'s condition evaluates first, where it is no value facts name and a
/// `let` could bind it (`bindable`): what `Checker::tested_bind` reads to name it.
#[derive(Debug)]
pub(in crate::check) struct LeadTest {
    /// The operand as Core W prints it, as an identical one prints too.
    key: String,
    /// The integer locals it reads, as names resolve at the `if`.
    ids: Vec<usize>,
    /// The `if`.
    stmt: Span,
    /// The locals code inside the `if` assigns or lends `&mut`.
    written: HashSet<String>,
    /// The other copies of the operand inside the `if`, each reading the locals the test
    /// reads (nothing in the `if` binds their names); `None` where a binder the scan does not
    /// read (a `match` arm's) might.
    copies: Option<Vec<Span>>,
    /// The comparison, `operand op rhs`, where nothing in the `if` writes or binds what `rhs`
    /// reads, so that read at a copy it is what the test compared against.
    test: Option<(BinOp, Expr)>,
    /// Where the test is known true: the blocks its truth leads into.
    true_in: Vec<Span>,
}

/// What `if_scan` finds inside an `if`.
#[derive(Default)]
struct IfScan {
    written: HashSet<String>,
    bound: HashSet<String>,
    /// A binder other than a `let`'s or a counted `for`'s.
    other_binders: bool,
    /// Code made here that may run elsewhere or at once with it: a closure, a `par` body.
    made: bool,
    copies: Vec<Span>,
    /// The locals passed as they are to a call or a perform (a method's receiver too): one of
    /// `&mut` type is a write through it (`note_lead_test`).
    passed: HashSet<String>,
}

/// Whether `e` reads only integer locals, literals and `const`s through integer arithmetic,
/// so that it writes nothing and its value depends on nothing else: evaluated once by a `let`
/// where it was evaluated first, it is what each identical copy evaluated later computes while
/// no write to those locals intervenes. Its variables are pushed onto `names`.
fn bindable(e: &Expr, names: &mut Vec<String>) -> bool {
    match &e.kind {
        ExprKind::Var(x) => {
            names.push(x.clone());
            true
        }
        ExprKind::Int(_) | ExprKind::IntLit(..) | ExprKind::Const(..) => true,
        ExprKind::Binary(BinOp::WrapAdd | BinOp::WrapSub | BinOp::WrapMul, a, b) => {
            bindable(a, names) && bindable(b, names)
        }
        ExprKind::Call { callee, args, .. } => {
            Builtin::from_name(callee).is_some_and(|b| b.arith().is_some())
                && args.iter().all(|a| bindable(a, names))
        }
        _ => false,
    }
}

/// The local a write to place `p` lands in, by name.
fn root_name(p: &Expr) -> Option<&str> {
    match &p.kind {
        ExprKind::Var(x) => Some(x),
        ExprKind::Field(b, _) | ExprKind::Deref(b, _) => root_name(b),
        _ => None,
    }
}

/// The variables `e` reads, by name, at any depth.
fn var_names(e: &Expr, out: &mut Vec<String>) {
    if let ExprKind::Var(x) = &e.kind {
        out.push(x.clone());
    }
    Child::Expr(e).children(|c| match c {
        Child::Expr(x) => var_names(x, out),
        Child::Block(b) => walk::walk_block(b, &mut |x| {
            if let ExprKind::Var(n) = &x.kind {
                out.push(n.clone());
            }
        }),
    });
}

/// Of condition `c`, in which comparison `lead` is evaluated first: the blocks inside `c`
/// entered only where `lead` held, and whether `c` holds only where `lead` does. A condition
/// `if a { b } else { false }` (the surface's `a && b`) holds only where `a` does; any other
/// `if` in a condition's position (`a || b`, `!a`) promises nothing past its own `then`.
fn lead_regions(c: &Expr, lead: ExprId, out: &mut Vec<Span>) -> bool {
    if c.id == lead {
        return true;
    }
    let ExprKind::If(c2, t, e) = &c.kind else {
        return false;
    };
    if !lead_regions(c2, lead, out) {
        return false;
    }
    out.push(t.span);
    e.stmts.is_empty()
        && e.tail
            .as_deref()
            .is_some_and(|x| x.kind == ExprKind::Bool(false))
}

/// The scan of `e`, an `if`, for `note_lead_test`: what it writes and binds, and the copies of
/// `side`, its leading operand, which prints as `key`.
fn if_scan(e: &Expr, side: &Expr, key: &str) -> IfScan {
    let mut s = IfScan::default();
    scan_expr(e, (side, key), &mut s);
    s
}

fn scan_expr(e: &Expr, side: (&Expr, &str), s: &mut IfScan) {
    scan_node(e, side, s);
    Child::Expr(e).children(|c| match c {
        Child::Expr(x) => scan_expr(x, side, s),
        Child::Block(b) => walk::walk_nodes(b, &mut |n| match n {
            walk::Node::Expr(x) => scan_node(x, side, s),
            walk::Node::Let(name, ..) => {
                s.bound.insert(name.to_string());
            }
        }),
    });
}

/// One expression of `if_scan`, not its children.
fn scan_node(x: &Expr, (side, key): (&Expr, &str), s: &mut IfScan) {
    match &x.kind {
        ExprKind::Assign(p, _) | ExprKind::Borrow(Mutability::Mut, p) => {
            if let Some(name) = root_name(p) {
                s.written.insert(name.to_string());
            }
        }
        ExprKind::For { var, .. } => {
            s.bound.insert(var.clone());
        }
        ExprKind::Closure { .. } | ExprKind::Dyn { .. } | ExprKind::Par { .. } => s.made = true,
        ExprKind::Match { .. }
        | ExprKind::VariantMatch { .. }
        | ExprKind::ReflectMatch { .. }
        | ExprKind::FieldLoop { .. } => s.other_binders = true,
        ExprKind::Call { args, .. } | ExprKind::Perform { args, .. } => {
            for a in args {
                if let ExprKind::Var(name) = &a.kind {
                    s.passed.insert(name.clone());
                }
            }
        }
        _ => {}
    }
    if x.span != side.span
        && std::mem::discriminant(&x.kind) == std::mem::discriminant(&side.kind)
        && print::expr(x) == key
    {
        s.copies.push(x.span);
    }
}

/// Whether no `Panic` capability is in scope, so the surface's `-` and `+` are the proved
/// forms, which add no abort edge (R-OverflowFact clause 16), rather than `sub[p]`, `add[p]`.
fn trapless(ctx: &Ctx) -> bool {
    !ctx.caps().any(|(_, c)| c.sig.effect == "Panic")
}

/// `lhs -% rhs` or `lhs +% rhs`: its trapping form's proved built-in and that form's call.
fn unwrapped(e: &Expr) -> Option<(ProvedOp, Expr)> {
    let ExprKind::Binary(op, a, b) = &e.kind else {
        return None;
    };
    let op = match op {
        BinOp::WrapAdd => ProvedOp::Add,
        BinOp::WrapSub => ProvedOp::Sub,
        _ => return None,
    };
    let call = ExprKind::Call {
        callee: op.name().to_string(),
        targs: Vec::new(),
        caps: Vec::new(),
        args: vec![(**a).clone(), (**b).clone()],
    };
    Some((
        op,
        Expr {
            kind: call,
            span: e.span,
            id: e.id,
        },
    ))
}

/// `Rewrite::Unwrap` of `e`, an operand that may wrap (`unwrapped`), the trapping form `form`
/// of it: `in_range` where the facts keep `form` in range, `fixes` where that form also makes
/// what was refused hold.
fn unwrap_rewrite(
    e: &Expr,
    form: &Expr,
    (in_range, fixes): (bool, bool),
    trapless: bool,
) -> Option<Rewrite> {
    let (ExprKind::Binary(op, a, b), ExprKind::Call { .. }) = (&e.kind, &form.kind) else {
        return None;
    };
    Some(Rewrite::Unwrap {
        at: e.span,
        lhs: a.span,
        rhs: b.span,
        add: *op == BinOp::WrapAdd,
        in_range,
        fixes: in_range && fixes,
        edit: in_range && fixes && trapless,
    })
}

impl<'p> Checker<'p> {
    /// At `if` `e`, before its condition runs: the operand the condition evaluates first, when a
    /// comparison tests it, it is no value facts name (so the test gives no fact, R-OverflowFact
    /// clause 4) and a `let` could bind it, recorded for `tested_bind`. Of an `if` in the
    /// condition of another (the surface's `&&`), the outer one is kept.
    pub(in crate::check) fn note_lead_test(&mut self, ctx: &Ctx, flow: &Flow, e: &Expr) {
        let ExprKind::If(c, ..) = &e.kind else {
            return;
        };
        let mut lead = &**c;
        while let ExprKind::If(c, ..) = &lead.kind {
            lead = c;
        }
        let ExprKind::Binary(
            op @ (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq),
            side,
            rhs,
        ) = &lead.kind
        else {
            return;
        };
        let mut names = Vec::new();
        if !bindable(side, &mut names) || self.affine_of(ctx, flow, side).is_some() {
            return;
        }
        let Some(ids) = (names.iter())
            .map(|x| ctx.int_local(flow, x))
            .collect::<Option<Vec<_>>>()
        else {
            return;
        };
        if (self.lead_tests.get(&side.span)).is_some_and(|t| t.stmt.lo < e.span.lo) {
            return;
        }
        let key = print::expr(side);
        let mut s = if_scan(e, side, &key);
        if s.made {
            return;
        }
        // An `&mut` local handed to a call is written through, though no borrow is taken.
        let mutable = |x: &String| {
            matches!(ctx.lookup(x), Some(Binding::Local(id))
                if matches!(ctx.locals[*id].ty(), Ty::Borrow(Mutability::Mut, ..)))
        };
        let through: Vec<String> = s.passed.iter().filter(|x| mutable(x)).cloned().collect();
        s.written.extend(through);
        let shadowed = |xs: &[String]| {
            s.other_binders
                || xs
                    .iter()
                    .any(|x| s.bound.contains(x) || s.written.contains(x))
        };
        let mut read = Vec::new();
        var_names(rhs, &mut read);
        let test = (!shadowed(&read)).then(|| (*op, (**rhs).clone()));
        let copies = (!shadowed(&names)).then_some(s.copies);
        let mut true_in = Vec::new();
        if lead_regions(c, lead.id, &mut true_in)
            && let ExprKind::If(_, then, _) = &e.kind
        {
            true_in.push(then.span);
        }
        let t = LeadTest {
            key,
            ids,
            stmt: e.span,
            written: s.written,
            copies,
            test,
            true_in,
        };
        self.lead_tests.insert(side.span, t);
    }

    /// `Rewrite::Bind` of argument `i` of a call (`check_entry_facts`), `e`, no value facts
    /// name, where an `if` holding it tests an identical copy before it (`note_lead_test`), over
    /// the same locals, none of which code in the `if` writes: one `let` before the `if` makes
    /// the test and `e` the local, and every other copy in the `if` where nothing there binds
    /// the names they read. Of several such `if`s, the outermost whose test, with those of the
    /// `if`s inside it the `let` names too, entails every entry fact `requires` there, as the
    /// local's own bounds (its value's, its type's range) do with them (`fixes`); where none
    /// does, the innermost, as a suggestion.
    pub(super) fn tested_bind(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (params, requires): (&[&str], &[Require]),
        (args, from): (&[Expr], usize),
        i: usize,
    ) -> Option<Rewrite> {
        let e = args.get(i)?;
        let mut names = Vec::new();
        if !bindable(e, &mut names) {
            return None;
        }
        let ids: Vec<usize> = (names.iter())
            .map(|x| ctx.int_local(flow, x))
            .collect::<Option<_>>()?;
        let key = print::expr(e);
        let at = e.span;
        let mut found: Vec<(&Span, &LeadTest)> = (self.lead_tests.iter())
            .filter(|(test, t)| {
                t.key == key
                    && t.ids == ids
                    && (t.stmt.file, t.stmt.item) == (at.file, at.item)
                    && t.stmt.lo <= at.lo
                    && at.hi <= t.stmt.hi
                    && test.hi <= at.lo
                    && names.iter().all(|x| !t.written.contains(x))
            })
            .collect();
        found.sort_by_key(|(test, t)| (t.stmt.lo, test.lo));
        // The copies, where the scan of the `if` kept them, hold `at`, a copy inside it.
        let uses = |t: &LeadTest| t.copies.clone().unwrap_or_else(|| vec![at]);
        // The bounds a test gives the bound local at `at`, where `at` lies where it held.
        let bounds = |t: &LeadTest| -> Vec<super::Bound> {
            let within = (t.true_in.iter()).any(|s| s.lo <= at.lo && at.hi <= s.hi);
            let Some((op, rhs)) = t.test.as_ref().filter(|_| within) else {
                return Vec::new();
            };
            let Some(v) = self.affine_of(ctx, flow, rhs) else {
                return Vec::new();
            };
            match op {
                BinOp::Lt => vec![super::Bound::Le(v.plus(-1))],
                BinOp::Le => vec![super::Bound::Le(v)],
                BinOp::Gt => vec![super::Bound::Ge(v.plus(1))],
                BinOp::Ge => vec![super::Bound::Ge(v)],
                _ => vec![super::Bound::Le(v), super::Bound::Ge(v)],
            }
        };
        let own: Vec<super::Bound> = {
            let mut bs = self.value_bounds(ctx, flow, e);
            if let Some(r) = self.operand_int_ty(ctx, e).and_then(|t| int_range(&t)) {
                bs.push(super::Bound::Ge(Affine::constant(r.assume.0)));
                bs.push(super::Bound::Le(Affine::constant(r.assume.1)));
            }
            bs
        };
        let fixes = |k: usize| {
            let (_, t) = found[k];
            let named = uses(t);
            let bs: Vec<super::Bound> = (found[k..].iter())
                .filter(|(test, _)| **test == *found[k].0 || named.contains(test))
                .flat_map(|(_, u)| bounds(u))
                .chain(own.iter().copied())
                .collect();
            (requires.iter())
                .all(|r| self.entailed_with(ctx, flow, (params, r), (args, from), (i, &bs)))
        };
        let (k, fixes) = match (0..found.len()).find(|&k| fixes(k)) {
            Some(k) => (k, true),
            None => (found.len().checked_sub(1)?, false),
        };
        let (test, t) = found[k];
        Some(Rewrite::Bind {
            stmt: t.stmt,
            test: *test,
            uses: uses(t),
            fixes,
        })
    }

    /// Whether entry fact `r` of a call holds where argument `i` stands for `bounds` (an upper
    /// one where the atom needs it small, a lower one where large, as R-EntryFact clause 9
    /// reads an argument's bounds) and every other argument as `entry_atoms` reads it.
    fn entailed_with(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (params, r): (&[&str], &Require),
        call: (&[Expr], usize),
        (i, bounds): (usize, &[super::Bound]),
    ) -> bool {
        let small = match r.op {
            FactOp::Lt | FactOp::Le => Some(true),
            FactOp::Gt | FactOp::Ge => Some(false),
            FactOp::Eq | FactOp::Ne => None,
        };
        let side = |t: &FactTerm, need: Option<bool>| {
            let mut out = Vec::new();
            if let [root] = t.path.as_slice()
                && params.get(i) == Some(&root.as_str())
            {
                for &b in bounds {
                    if let (super::Bound::Le(v), Some(true)) | (super::Bound::Ge(v), Some(false)) =
                        (b, need)
                    {
                        out.extend(fact_value(t, |_| Some(v)));
                    }
                }
            } else {
                self.call_bounds(ctx, flow, params, t, call, (need, &mut out));
            }
            out
        };
        let (ls, rs) = (side(&r.lhs, small), side(&r.rhs, small.map(|s| !s)));
        let atoms: Vec<Atom> = (ls.iter())
            .flat_map(|&a| rs.iter().map(move |&b| fact_atom(r.op, a, b)))
            .collect();
        let extra: Vec<Affine> = atoms.iter().flat_map(Atom::affines).collect();
        let facts = self.facts_with_ranges(ctx, flow, &extra);
        atoms.iter().any(|&a| facts.entails_atom(a))
    }

    /// `e` as `unwrapped` gives it, where its trapping form is a value of the fragment (one
    /// operand a term, the other a literal or `const`, R-OverflowFact clause 2), so that the
    /// facts follow it where they keep it in range.
    fn fragment_form(&self, ctx: &Ctx, flow: &Flow, e: &Expr) -> Option<(ProvedOp, Expr)> {
        let (op, form) = unwrapped(e)?;
        self.affine_of(ctx, flow, &form).map(|_| (op, form))
    }

    /// R-EntryFact's `Rewrite::Unwrap` of argument `i` of a call (`check_entry_facts`), an
    /// operand that may wrap: whether its trapping form is in range here, and whether, that form
    /// passed instead, the facts entail entry fact `r`.
    pub(super) fn unwrap_entry(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (params, r): (&[&str], &Require),
        (args, from): (&[Expr], usize),
        i: usize,
    ) -> Option<Rewrite> {
        let e = args.get(i)?;
        let (op, form) = self.fragment_form(ctx, flow, e)?;
        let in_range = self.form_in_range(ctx, flow, op, &form);
        let mut passed = args.to_vec();
        passed[i] = form.clone();
        let (atoms, facts) = self.entry_atoms(
            ctx,
            flow,
            (params, std::slice::from_ref(r)),
            (&passed, from),
        );
        let fixes = (atoms.iter()).all(|(_, a, _)| a.iter().any(|&a| facts.entails_atom(a)));
        unwrap_rewrite(e, &form, (in_range, fixes), trapless(ctx))
    }

    /// R-OverflowFact's `Rewrite::Unwrap` of an operand of `op` at `args` that may wrap, from
    /// operand `from` on, the ones clause 13 reads as values (`check_proved`): whether its
    /// trapping form is in range here, and whether, that form in its place, clause 13 then
    /// holds of the site, of result type `ty` with lane range `r`.
    pub(super) fn unwrap_proved(
        &self,
        ctx: &mut Ctx,
        flow: &Flow,
        op: ProvedOp,
        (args, from): (&[Expr], usize),
        (ty, r, amount): (&Ty, IntRange, Option<&Ty>),
    ) -> Option<Rewrite> {
        let (i, (inner, form)) = (args.iter().enumerate().skip(from))
            .find_map(|(i, e)| Some((i, self.fragment_form(ctx, flow, e)?)))?;
        // Read where the site is, after the later operands ran: only where they wrote nothing.
        if !args[i + 1..].iter().all(|a| self.unchanged_by(ctx, a)) {
            return unwrap_rewrite(&args[i], &form, (false, false), false);
        }
        let in_range = self.form_in_range(ctx, flow, inner, &form);
        let mut passed = args.to_vec();
        passed[i] = form.clone();
        let fixes = matches!(
            self.clause13(ctx, flow, op, &passed, (ty, r, amount)),
            Some(None)
        );
        unwrap_rewrite(&args[i], &form, (in_range, fixes), trapless(ctx))
    }

    /// Whether the facts keep `form`, the proved `op`'s call over two operands, within the
    /// range of its operands' integer type (R-OverflowFact clause 13).
    fn form_in_range(&self, ctx: &Ctx, flow: &Flow, op: ProvedOp, form: &Expr) -> bool {
        let ExprKind::Call { args, .. } = &form.kind else {
            return false;
        };
        let Some(ty) = (args.iter()).find_map(|a| self.operand_int_ty(ctx, a)) else {
            return false;
        };
        let Some(r) = int_range(&ty) else {
            return false;
        };
        matches!(self.sum_in_range(ctx, flow, op, args, r, &ty), Some(None))
    }

    /// The integer type of operand `e` where it is a place or a suffixed literal, or an
    /// arithmetic operation on one (both operands have its type, R-OverflowFact clause 1).
    fn operand_int_ty(&self, ctx: &Ctx, e: &Expr) -> Option<Ty> {
        let ty = match &e.kind {
            ExprKind::IntLit(_, Some(t)) => Ty::Fixed(*t),
            ExprKind::Binary(_, a, b) => {
                return self
                    .operand_int_ty(ctx, a)
                    .or_else(|| self.operand_int_ty(ctx, b));
            }
            ExprKind::Call { callee, args, .. }
                if Builtin::from_name(callee).is_some_and(|b| b.arith().is_some()) =>
            {
                return args.iter().find_map(|a| self.operand_int_ty(ctx, a));
            }
            _ => strip_borrows(&self.field_path(ctx, e)?.1).clone(),
        };
        int_range(&ty).map(|_| ty)
    }
}
