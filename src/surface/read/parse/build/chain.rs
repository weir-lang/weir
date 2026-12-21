//! Comparison chains `a < b <= c` and memberships `x in lo..hi` (surface.md §5), built as the
//! `&&` of their comparisons. Each operand is evaluated once, in the order written (`x` first
//! in a membership), and a comparison that fails ends the chain before the next operand runs.
//! An operand that runs no code (a literal, a path, a local and its fields) is read in place,
//! so the comparisons keep their facts of it (core.md R-OverflowFact clause 4); one compared
//! twice that runs code is bound once to a local `__cmpN`, as is one that a later operand's
//! code would otherwise run before (a local's read included: that code may write it through a
//! borrow or a closure it holds), whose facts then pass through the local's `let`.

use super::*;

/// What reading an operand does.
enum Read {
    /// Nothing that changes: a literal, a negative one, a path (`T::MAX`, a variant).
    Value,
    /// Reads a place, a local and its fields, which the code of another operand could write.
    Place,
    /// Runs code: a call, an index, arithmetic, a block.
    Runs,
}

/// A step of a chain's evaluation: an operand's turn, in written order, or a comparison.
#[derive(Clone, Copy)]
enum Step {
    Eval(usize),
    Test(usize, BinOp, usize),
}

/// The comparison an `ExprBinary` node makes: one operator token, as a shift has two.
fn cmp_of(n: &Node) -> Option<BinOp> {
    if n.kind != SyntaxKind::ExprBinary {
        return None;
    }
    let mut toks = n.tokens();
    let op = match toks.next()?.kind {
        TokenKind::Sym(Sym::Lt) => BinOp::Lt,
        TokenKind::Sym(Sym::Le) => BinOp::Le,
        TokenKind::Sym(Sym::Gt) => BinOp::Gt,
        TokenKind::Sym(Sym::Ge) => BinOp::Ge,
        TokenKind::Sym(Sym::EqEq) => BinOp::Eq,
        TokenKind::Sym(Sym::Ne) => BinOp::Ne,
        _ => return None,
    };
    toks.next().is_none().then_some(op)
}

/// Whether `n` continues a chain: a comparison whose left operand, unparenthesised, is one (the
/// parser nests a chain to the left).
pub(super) fn is_chain(n: &Node) -> bool {
    cmp_of(n).is_some() && n.child_nodes().next().and_then(cmp_of).is_some()
}

fn read_of(e: &Expr) -> Read {
    match &e.kind {
        ExprKind::Unit
        | ExprKind::Bool(_)
        | ExprKind::Int(..)
        | ExprKind::Byte(_)
        | ExprKind::Char(_)
        | ExprKind::Float(..)
        | ExprKind::Str(_)
        | ExprKind::ByteStr(_)
        | ExprKind::Path(_) => Read::Value,
        ExprKind::Unary(UnOp::Neg, k)
            if matches!(k.kind, ExprKind::Int(..) | ExprKind::Float(..)) =>
        {
            Read::Value
        }
        ExprKind::Name(_) => Read::Place,
        ExprKind::Field(base, _) | ExprKind::Unary(UnOp::Deref, base) => match read_of(base) {
            Read::Place => Read::Place,
            _ => Read::Runs,
        },
        _ => Read::Runs,
    }
}

fn join(a: Span, b: Span) -> Span {
    Span { hi: b.hi, ..a }
}

impl Builder<'_> {
    /// `e₀ op₁ e₁ op₂ e₂ …`, `n` its last comparison: `e₀ op₁ e₁ && e₁ op₂ e₂ && …`.
    pub(super) fn chain(&self, n: &Node) -> Expr {
        let (mut nodes, mut ops) = (Vec::new(), Vec::new());
        let mut at = n;
        while let Some(op) = cmp_of(at) {
            let mut kids = at.child_nodes();
            let (l, r) = (kids.next().unwrap(), kids.next().unwrap());
            nodes.push(r);
            ops.push(op);
            at = l;
        }
        nodes.push(at);
        nodes.reverse();
        ops.reverse();
        let mut steps = vec![Step::Eval(0)];
        for (i, &op) in ops.iter().enumerate() {
            steps.push(Step::Eval(i + 1));
            steps.push(Step::Test(i, op, i + 1));
        }
        self.comparisons(&nodes, &steps, n.span(self.file))
    }

    /// `x in lo..hi`: `x >= lo && x < hi` (`x <= hi` for `..=`), `x` evaluated first.
    pub(super) fn membership(&self, n: &Node) -> Expr {
        let nodes: Vec<&Node> = n.child_nodes().collect();
        let inclusive = n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::DotDotEq));
        let upper = if inclusive { BinOp::Le } else { BinOp::Lt };
        let steps = [
            Step::Eval(0),
            Step::Eval(1),
            Step::Test(0, BinOp::Ge, 1),
            Step::Eval(2),
            Step::Test(0, upper, 2),
        ];
        self.comparisons(&nodes, &steps, n.span(self.file))
    }

    /// The `&&` of `steps`' comparisons over operands `nodes`, each `Eval` that binds a local a
    /// `let` of a block holding the rest.
    fn comparisons(&self, nodes: &[&Node], steps: &[Step], span: Span) -> Expr {
        let mut exprs: Vec<Option<Expr>> = nodes.iter().map(|n| Some(self.expr(n))).collect();
        let reads: Vec<Read> = exprs.iter().flatten().map(read_of).collect();
        let mut uses = vec![0usize; nodes.len()];
        for s in steps {
            if let Step::Test(a, _, b) = *s {
                uses[a] += 1;
                uses[b] += 1;
            }
        }
        let bound = bound(&reads, &uses, steps);
        // Nested chains in the same item must not shadow one another's operands.
        let first = self.cmp_temps.get();
        self.cmp_temps.set(first + nodes.len());
        let temp = |k: usize, at: Span| Ident {
            name: format!("__cmp{}", first + k),
            span: at,
        };
        // Each segment: the turns before a comparison, then the comparison.
        let mut segments = Vec::new();
        let mut turns = Vec::new();
        for s in steps {
            match *s {
                Step::Eval(k) => turns.push(k),
                Step::Test(a, op, b) => segments.push((std::mem::take(&mut turns), (a, op, b))),
            }
        }
        // Operands in reading order; the last read takes the expression.
        let mut operand = |k: usize| -> Expr {
            let e = exprs[k].as_ref().unwrap();
            uses[k] -= 1;
            if bound[k] {
                let at = e.span;
                Expr {
                    kind: ExprKind::Name(temp(k, at)),
                    span: at,
                }
            } else if uses[k] == 0 {
                exprs[k].take().unwrap()
            } else {
                e.clone()
            }
        };
        let mut tests: Vec<(Vec<usize>, Expr)> = Vec::with_capacity(segments.len());
        for (turns, (a, op, b)) in segments {
            let (l, r) = (operand(a), operand(b));
            let at = if l.span.lo <= r.span.lo {
                join(l.span, r.span)
            } else {
                join(r.span, l.span)
            };
            let test = Expr {
                kind: ExprKind::Binary(op, Box::new(l), Box::new(r)),
                span: at,
            };
            tests.push((turns, test));
        }
        let mut rest: Option<Expr> = None;
        for (turns, test) in tests.into_iter().rev() {
            let at = join(test.span, span);
            let mut e = match rest {
                Some(r) => Expr {
                    kind: ExprKind::Binary(BinOp::And, Box::new(test), Box::new(r)),
                    span: at,
                },
                None => test,
            };
            let mut binds = turns.into_iter().filter(|&k| bound[k]).peekable();
            if let Some(&k) = binds.peek() {
                let at = join(exprs[k].as_ref().unwrap().span, at);
                let lets = (binds.map(|k| {
                    let init = exprs[k].take().unwrap();
                    Stmt::Let {
                        name: temp(k, init.span),
                        ty: None,
                        span: init.span,
                        init,
                    }
                }))
                .collect();
                e = Expr {
                    kind: ExprKind::Block(Block {
                        stmts: lets,
                        tail: Some(Box::new(e)),
                        span: at,
                        end: span_end(at),
                    }),
                    span: at,
                };
            }
            rest = Some(e);
        }
        let mut e = rest.expect("a chain compares");
        e.span = span;
        e
    }
}

/// Which operands are bound to a local, `reads` saying what reading each does and `uses` how
/// many comparisons read it: one that runs code and is compared twice, and one that, run or read
/// in place, would follow code a later operand runs.
fn bound(reads: &[Read], uses: &[usize], steps: &[Step]) -> Vec<bool> {
    let mut bound: Vec<bool> = (reads.iter().zip(uses))
        .map(|(r, &u)| matches!(r, Read::Runs) && u > 1)
        .collect();
    let mut events: Vec<(usize, bool)> = Vec::new();
    loop {
        // What runs (`true`) or is read, in order, as `comparisons` emits it.
        events.clear();
        for s in steps {
            match *s {
                Step::Eval(k) if bound[k] => events.push((k, true)),
                Step::Eval(_) => {}
                Step::Test(a, _, b) => {
                    for k in [a, b] {
                        match reads[k] {
                            _ if bound[k] => {}
                            Read::Runs => events.push((k, true)),
                            Read::Place => events.push((k, false)),
                            Read::Value => {}
                        }
                    }
                }
            }
        }
        let late = (events.iter().enumerate()).find_map(|(i, &(k, _))| {
            (events[..i].iter())
                .any(|&(m, runs)| runs && m > k)
                .then_some(k)
        });
        match late {
            Some(k) => bound[k] = true,
            None => return bound,
        }
    }
}

/// Takes out of condition `cond` the `let`s of the chain it evaluates first (its leftmost
/// operand under `&&` and `||`), which bind before any comparison runs, leaving that chain's
/// comparisons: an `if` binds them around itself, so its branches keep the comparisons' facts,
/// which core.md R-OverflowFact clause 4 reads through no block binding a call's value.
pub(super) fn hoist(cond: &mut Expr) -> Vec<Stmt> {
    let (lets, rest) = match &mut cond.kind {
        ExprKind::Binary(BinOp::And | BinOp::Or, l, _) => return hoist(l),
        ExprKind::Block(b) => {
            let temps =
                |s: &Stmt| matches!(s, Stmt::Let { name, .. } if name.name.starts_with("__cmp"));
            if b.stmts.is_empty() || !b.stmts.iter().all(temps) {
                return Vec::new();
            }
            let lets = std::mem::take(&mut b.stmts);
            let tail = b
                .tail
                .take()
                .expect("a chain's block ends in its comparisons");
            (lets, tail)
        }
        _ => return Vec::new(),
    };
    *cond = *rest;
    lets
}

/// The empty span at the end of `s`.
pub(super) fn span_end(s: Span) -> Span {
    Span { lo: s.hi, ..s }
}
