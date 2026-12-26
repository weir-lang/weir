//! Blocks, expressions and patterns of the typed view, from their nodes. They call the
//! builder's tokens and types (`build.rs`).

use super::*;
use crate::surface::read::fmt_spec;

/// The operands of condition `n` when it is an `&&` chain with a `let` among them.
fn let_chain(n: &Node) -> Option<Vec<&Node>> {
    let and = |n: &Node| {
        n.kind == SyntaxKind::ExprBinary
            && n.tokens()
                .next()
                .is_some_and(|t| t.kind == TokenKind::Sym(Sym::AndAnd))
    };
    let (mut tests, mut left) = (Vec::new(), n);
    while and(left) {
        let mut sides = left.child_nodes();
        left = sides.next()?;
        tests.extend(sides);
    }
    tests.push(left);
    tests.reverse();
    (tests.len() > 1 && tests.iter().any(|t| t.kind == SyntaxKind::LetCond)).then_some(tests)
}

/// Whether `e` only makes a literal's or a name's value, or leaves with one.
fn runs_nothing(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Unit
        | ExprKind::Bool(_)
        | ExprKind::Int(..)
        | ExprKind::Byte(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_)
        | ExprKind::ByteStr(_)
        | ExprKind::Name(_)
        | ExprKind::Path(_)
        | ExprKind::Continue(_) => true,
        ExprKind::Unary(UnOp::Neg, k) => matches!(k.kind, ExprKind::Int(..) | ExprKind::Float(..)),
        ExprKind::Return(v) | ExprKind::Break(_, v) => v.as_deref().is_none_or(runs_nothing),
        ExprKind::Block(b) => b.stmts.is_empty() && b.tail.as_deref().is_none_or(runs_nothing),
        _ => false,
    }
}

impl<'s> Builder<'s> {
    /// The block child of `n`, which the parser always makes for these constructs: an empty
    /// one, with the block's spans, for a body a declarations parse kept as tokens
    /// (`SyntaxKind::Skipped`, `ast::Bodies::Skip`), which holds no node `block` reads.
    pub(super) fn block_in(&self, n: &Node) -> Block {
        let body =
            (n.child_nodes()).find(|c| matches!(c.kind, SyntaxKind::Block | SyntaxKind::Skipped));
        self.block(body.expect("a parsed body"))
    }

    /// Pattern `p` of a binder that is a name in the elaborated form: that name, at the
    /// pattern, and the `let p = name;` its scope starts with.
    fn bind_pattern(&self, name: String, p: &Node) -> (Ident, Stmt) {
        let pattern = self.pattern(p);
        let span = pattern.span();
        let var = Ident { name, span };
        let init = Expr {
            kind: ExprKind::Name(var.clone()),
            span,
        };
        let bind = Stmt::LetPat {
            pattern,
            ty: None,
            init,
            els: None,
            span,
        };
        (var, bind)
    }

    /// The parameters under `n`, `p: T` for a pattern `p` as `__argN: T`, and the
    /// `let p = __argN;`s a body starts with (surface.md §5).
    pub(super) fn params_apart(&self, n: &Node) -> (Vec<Param>, Vec<Stmt>) {
        let mut binds = Vec::new();
        let params = (n.child_nodes_of(SyntaxKind::Param).enumerate())
            .map(|(i, p)| match p.child_node(SyntaxKind::Pattern) {
                Some(pattern) => {
                    let (name, bind) = self.bind_pattern(format!("__arg{i}"), pattern);
                    binds.push(bind);
                    self.param_named(name, p)
                }
                None => self.param(p),
            })
            .collect();
        (params, binds)
    }

    pub(super) fn block(&self, n: &Node) -> Block {
        let mut scopes = Vec::new();
        let mut stmts = Vec::new();
        let mut tail = None;
        let outer = self.block_consts_in(n);
        for ch in n.child_nodes() {
            match ch.kind {
                SyntaxKind::Error => {}
                SyntaxKind::Const => self.block_const(ch),
                SyntaxKind::StmtLet => {
                    let span = ch.span(self.file);
                    let ty = ch.child_node(SyntaxKind::Ty).map(|t| self.ty(t));
                    let pattern = ch.child_node(SyntaxKind::Pattern).map(|p| self.pattern(p));
                    let els = ch.child_node(SyntaxKind::Block).map(|b| self.block(b));
                    // `let x: T;` has no initialiser node: its initialiser is `uninit` (R-Init).
                    let init = ch
                        .child_nodes()
                        .find(|c| {
                            !matches!(
                                c.kind,
                                SyntaxKind::Ty | SyntaxKind::Pattern | SyntaxKind::Block
                            )
                        })
                        .map_or(
                            Expr {
                                kind: ExprKind::Uninit,
                                span,
                            },
                            |n| self.expr(n),
                        );
                    stmts.push(match (pattern, els) {
                        (None, None) => Stmt::Let {
                            name: self.const_name(self.first_ident(ch)),
                            ty,
                            init,
                            span,
                        },
                        // A name before `else` is the pattern it is in a `match` arm.
                        (pattern, els) => Stmt::LetPat {
                            pattern: pattern
                                .unwrap_or_else(|| self.name_pattern(self.first_ident(ch))),
                            ty,
                            init,
                            els,
                            span,
                        },
                    });
                }
                SyntaxKind::StmtWith => scopes.push((ch, std::mem::take(&mut stmts))),
                SyntaxKind::StmtExpr => {
                    let e_node = ch.child_nodes().next().unwrap();
                    stmts.push(Stmt::Expr(self.expr(e_node)));
                }
                _ => {
                    tail = Some(Box::new(self.expr(ch)));
                }
            }
        }
        self.end_block_consts(outer);
        let end = n
            .tokens()
            .rev()
            .find(|t| t.kind == TokenKind::Sym(Sym::RBrace))
            .map(|t| t.span(self.file))
            .unwrap_or_else(|| n.span(self.file));
        // Fold inside out so no suffix is cloned or walked twice.
        let span = n.span(self.file);
        let mut body = Block {
            stmts,
            tail,
            span,
            end,
        };
        for (head, prefix) in scopes.into_iter().rev() {
            body.span.lo = head.hi;
            let scope = Expr {
                kind: self.with_body(head, body),
                span: Span {
                    lo: head.lo,
                    ..span
                },
            };
            body = Block {
                stmts: prefix,
                tail: Some(Box::new(scope)),
                span,
                end,
            };
        }
        body
    }

    fn with_body(&self, n: &Node, body: Block) -> ExprKind {
        let has_eq = n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::Assign));
        let mut target = self.ident_toks(n);
        let binder = has_eq.then(|| target.remove(0));
        ExprKind::With {
            binder,
            target,
            targs: self.targs_in(n),
            caps: n
                .child_node(SyntaxKind::CapArgs)
                .map(|ca| self.cap_args(ca)),
            args: n.child_node(SyntaxKind::Args).map(|a| self.args(a)),
            body,
        }
    }

    fn index_arg(&self, n: &Node) -> IndexArg {
        let (mut lo, mut hi, mut range) = (None, None, false);
        for c in &n.children {
            match c {
                Child::Node(e) => {
                    let mut e = self.expr(e);
                    if !matches!(e.kind, ExprKind::Int(_, None)) {
                        let span = e.span;
                        let kind = ExprKind::AsIndex(Box::new(e));
                        e = Expr { kind, span };
                    }
                    let e = Some(Box::new(e));
                    if range {
                        hi = e;
                    } else {
                        lo = e;
                    }
                }
                Child::Token(t) if t.kind == TokenKind::Sym(Sym::DotDot) => range = true,
                Child::Token(_) => {}
            }
        }
        if range {
            IndexArg::Range { lo, hi }
        } else {
            IndexArg::Elem(lo.expect("an index expression"))
        }
    }

    pub(super) fn expr(&self, n: &Node) -> Expr {
        let span = n.span(self.file);
        let kind = match n.kind {
            // `(e)` is `e`, with `e`'s span.
            SyntaxKind::ExprParen => return self.expr(n.child_nodes().next().unwrap()),
            SyntaxKind::ExprUnit => ExprKind::Unit,
            SyntaxKind::ExprTuple => {
                ExprKind::Tuple(n.child_nodes().map(|c| self.expr(c)).collect())
            }
            SyntaxKind::ExprLit => {
                let t = n.tokens().next().unwrap();
                match &t.kind {
                    TokenKind::Int(u, None) if self.text(t).starts_with("b'") => {
                        ExprKind::Byte(*u as u8)
                    }
                    TokenKind::Int(u, suf) => ExprKind::Int(*u, *suf),
                    TokenKind::Char(c) => ExprKind::Char(*c),
                    TokenKind::Float(suf) => {
                        let text = self.text(t);
                        let digits = &text[..text.len() - suf.map_or(0, |ft| ft.name().len())];
                        ExprKind::Float(crate::syntax::float_text(digits).into(), *suf)
                    }
                    // The lexer checked every escape (decision 389).
                    TokenKind::Str => match crate::syntax::decode_str(unquote(self.text(t))) {
                        Ok(s) => ExprKind::Str(s),
                        Err(_) => unreachable!("the lexer checks string escapes"),
                    },
                    // The lexer reported a bad character; the tree keeps the literal.
                    TokenKind::ByteStr => {
                        let text = self.text(t);
                        ExprKind::ByteStr(
                            crate::syntax::decode_bytes(&text[2..text.len() - 1])
                                .unwrap_or_default(),
                        )
                    }
                    TokenKind::Kw => ExprKind::Bool(self.text(t) == "true"),
                    _ => unreachable!(),
                }
            }
            SyntaxKind::ExprInterp => {
                let mut parts = Vec::new();
                for c in &n.children {
                    match c {
                        // The lexer checked every escape and brace.
                        Child::Token(t) => match t.kind {
                            TokenKind::Interp(p) => {
                                let text = crate::syntax::decode_interp(p.body(self.text(t)))
                                    .expect("the lexer checks interpolated text");
                                parts.push(InterpPart::Text(text, t.span(self.file)));
                            }
                            // A spec the lexer refused was reported there; `{e:}` writes as `{e}`.
                            TokenKind::FmtSpec => {
                                let spec = fmt_spec::read(&self.text(t)[1..]).and_then(Result::ok);
                                if let (Some(InterpPart::Expr(_, at)), Some(spec)) = (
                                    parts.last_mut(),
                                    spec.filter(|s| *s != fmt_spec::Spec::NONE),
                                ) {
                                    *at = Some((spec, t.span(self.file)));
                                }
                            }
                            _ => {}
                        },
                        Child::Node(e) => {
                            parts.push(InterpPart::Expr(Box::new(self.expr(e)), None))
                        }
                    }
                }
                ExprKind::Interp(parts)
            }
            SyntaxKind::ExprName => ExprKind::Name(self.const_name(self.first_ident(n))),
            SyntaxKind::ExprPath => ExprKind::Path(self.ident_toks(n)),
            SyntaxKind::ExprCall => {
                let callee_node = n
                    .child_nodes()
                    .find(|c| {
                        matches!(
                            c.kind,
                            SyntaxKind::ExprName | SyntaxKind::ExprPath | SyntaxKind::ExprParen
                        )
                    })
                    .unwrap();
                let callee = Box::new(self.expr(callee_node));
                // `Simd::<T, N>::op(…)`: the vector type is the call's one type argument.
                let lane_targs = (callee_node.child_node(SyntaxKind::TArgs))
                    .and_then(|ta| Some((ta, self.lanes(ta)?)));
                let targs = match lane_targs {
                    Some((ta, (lane, lanes))) => {
                        let head = self.first_ident(callee_node);
                        Some(vec![Ty {
                            kind: TyKind::Simd {
                                mask: head.name == "Mask",
                                lane: Box::new(lane),
                                lanes,
                            },
                            span: Span {
                                hi: ta.span(self.file).hi,
                                ..head.span
                            },
                        }])
                    }
                    None => self.targs_in(n),
                };
                let caps = n
                    .child_node(SyntaxKind::CapArgs)
                    .map(|ca| self.cap_args(ca));
                let args = n
                    .child_node(SyntaxKind::Args)
                    .map(|a| self.args(a))
                    .unwrap_or_default();
                ExprKind::Call {
                    callee,
                    targs,
                    caps,
                    args,
                }
            }
            SyntaxKind::ExprMethodCall => {
                let recv_node = n.child_nodes().next().unwrap();
                let recv = Box::new(self.expr(recv_node));
                let method = self.first_ident(n);
                let targs = self.targs_in(n);
                let args = n
                    .child_node(SyntaxKind::Args)
                    .map(|a| self.args(a))
                    .unwrap_or_default();
                ExprKind::MethodCall {
                    recv,
                    method,
                    targs,
                    args,
                }
            }
            SyntaxKind::ExprField => {
                let recv_node = n.child_nodes().next().unwrap();
                let recv = self.expr(recv_node);
                // `t.0`, `t.0.1` (one float token): the tuple fields `_0`, `_1` (decision 4486).
                let numbered = n
                    .tokens()
                    .find(|t| matches!(t.kind, TokenKind::Int(_, None) | TokenKind::Float(None)));
                let Some(t) = numbered else {
                    return Expr {
                        kind: ExprKind::Field(Box::new(recv), self.first_ident(n)),
                        span,
                    };
                };
                let at = t.span(self.file);
                let mut parts = self.text(t).split('.');
                let field = |i: &str| Ident {
                    name: format!("_{i}"),
                    span: at,
                };
                let first = parts.next().unwrap_or_default();
                let inner = ExprKind::Field(Box::new(recv), field(first));
                match parts.next() {
                    Some(second) => {
                        ExprKind::Field(Box::new(Expr { kind: inner, span }), field(second))
                    }
                    None => inner,
                }
            }
            SyntaxKind::ExprIndex => {
                let base = self.expr(n.child_nodes().next().unwrap());
                let index = self.index_arg(n.child_node(SyntaxKind::IndexArg).unwrap());
                ExprKind::Index {
                    base: Box::new(base),
                    index,
                }
            }
            SyntaxKind::ExprArray => {
                let mut parts = n.child_nodes();
                let elem = self.expr(parts.next().unwrap());
                let len = self.expr(parts.next().unwrap());
                let len = match len.kind {
                    ExprKind::Int(..) | ExprKind::Name(_) | ExprKind::Path(_) => len,
                    _ => Expr {
                        span: len.span,
                        kind: ExprKind::Name(self.len_const(len)),
                    },
                };
                ExprKind::ArrayRepeat {
                    elem: Box::new(elem),
                    len: Box::new(len),
                }
            }
            SyntaxKind::ExprArrayList => {
                ExprKind::ArrayList(n.child_nodes().map(|e| self.expr(e)).collect())
            }
            SyntaxKind::ExprStructLit => {
                let path = self.ident_toks(n);
                let targs = self.targs_in(n);
                let init = self.field_inits_in(n);
                ExprKind::StructLit { path, targs, init }
            }
            SyntaxKind::ExprNew => {
                let cap = n.child_node(SyntaxKind::CapArg).map(|c| self.cap_arg(c));
                let path = self.ident_toks(n);
                let targs = self.targs_in(n);
                let init = match n.child_node(SyntaxKind::Args) {
                    Some(a) => NewInit::Variant(Some(self.args(a))),
                    None if n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::LBrace)) => {
                        NewInit::Named(self.field_inits_in(n))
                    }
                    None => NewInit::Variant(None),
                };
                ExprKind::New {
                    cap,
                    path,
                    targs,
                    init,
                }
            }
            SyntaxKind::ExprUnary => {
                let op_tok = n.tokens().next().unwrap();
                let op = match op_tok.kind {
                    TokenKind::Sym(Sym::Minus) => UnOp::Neg,
                    TokenKind::Sym(Sym::Bang) => UnOp::Not,
                    TokenKind::Sym(Sym::Star) => UnOp::Deref,
                    _ => unreachable!(),
                };
                let inner = self.expr(n.child_nodes().next().unwrap());
                ExprKind::Unary(op, Box::new(inner))
            }
            SyntaxKind::ExprBorrow => {
                let m = self.has_kw(n, "mut") || self.has_kw(n, "out");
                let inner = self.expr(n.child_nodes().next().unwrap());
                ExprKind::Borrow(m, Box::new(inner))
            }
            SyntaxKind::ExprRange => {
                let mut exprs = n.child_nodes().map(|c| self.expr(c));
                let lo = Box::new(exprs.next().unwrap());
                let hi = Box::new(exprs.next().unwrap());
                let inclusive = n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::DotDotEq));
                ExprKind::Range { lo, hi, inclusive }
            }
            SyntaxKind::ExprBinary if super::chain::is_chain(n) => return self.chain(n),
            SyntaxKind::ExprIn => return self.membership(n),
            SyntaxKind::ExprIs => {
                let mut nodes = n.child_nodes();
                let scrutinee = self.expr(nodes.next().unwrap());
                let pattern = self.pattern(nodes.next().unwrap());
                // `&v[..] is p` tests the view the borrow makes, as `match &v[..]` does.
                let (borrow, scrutinee) = match scrutinee.kind {
                    ExprKind::Borrow(m, inner) => (Some(m), inner),
                    _ => (None, Box::new(scrutinee)),
                };
                let answer = |pattern: Pattern, b: bool| Arm {
                    pattern,
                    guard: None,
                    body: Expr {
                        kind: ExprKind::Bool(b),
                        span,
                    },
                    span,
                };
                ExprKind::Match {
                    borrow,
                    scrutinee,
                    arms: vec![
                        answer(pattern, true),
                        answer(Pattern::Wildcard(span), false),
                    ],
                    form: MatchForm::Is,
                }
            }
            SyntaxKind::ExprBinary => {
                let mut exprs = n.child_nodes().map(|c| self.expr(c));
                let lhs = exprs.next().unwrap();
                let rhs = exprs.next().unwrap();
                let op_tok = n.tokens().next().unwrap();
                // `<<` and `>>` are two adjacent `<` or `>` tokens (`>>` is never one token, so
                // `Vec<Vec<Int>>` still closes its type arguments).
                let doubled = |sym: Sym| {
                    n.tokens()
                        .nth(1)
                        .is_some_and(|t| t.kind == TokenKind::Sym(sym) && t.lo == op_tok.hi)
                };
                let op = match op_tok.kind {
                    TokenKind::Sym(Sym::Plus) => BinOp::Add,
                    TokenKind::Sym(Sym::Minus) => BinOp::Sub,
                    TokenKind::Sym(Sym::Star) => BinOp::Mul,
                    TokenKind::Sym(Sym::Slash) => BinOp::Div,
                    TokenKind::Sym(Sym::Percent) => BinOp::Rem,
                    TokenKind::Sym(Sym::WrapAdd) => BinOp::WrapAdd,
                    TokenKind::Sym(Sym::WrapSub) => BinOp::WrapSub,
                    TokenKind::Sym(Sym::WrapMul) => BinOp::WrapMul,
                    TokenKind::Sym(Sym::SatAdd) => BinOp::SatAdd,
                    TokenKind::Sym(Sym::SatSub) => BinOp::SatSub,
                    TokenKind::Sym(Sym::SatMul) => BinOp::SatMul,
                    TokenKind::Sym(Sym::Amp) => BinOp::BitAnd,
                    TokenKind::Sym(Sym::Pipe) => BinOp::BitOr,
                    TokenKind::Sym(Sym::Caret) => BinOp::BitXor,
                    TokenKind::Sym(Sym::Lt) if doubled(Sym::Lt) => BinOp::Shl,
                    TokenKind::Sym(Sym::Gt) if doubled(Sym::Gt) => BinOp::Shr,
                    TokenKind::Sym(Sym::Lt) => BinOp::Lt,
                    TokenKind::Sym(Sym::Gt) => BinOp::Gt,
                    TokenKind::Sym(Sym::Le) => BinOp::Le,
                    TokenKind::Sym(Sym::Ge) => BinOp::Ge,
                    TokenKind::Sym(Sym::EqEq) => BinOp::Eq,
                    TokenKind::Sym(Sym::Ne) => BinOp::Ne,
                    TokenKind::Sym(Sym::AndAnd) => BinOp::And,
                    TokenKind::Sym(Sym::OrOr) => BinOp::Or,
                    _ => unreachable!(),
                };
                ExprKind::Binary(op, Box::new(lhs), Box::new(rhs))
            }
            SyntaxKind::ExprTry => {
                let inner = self.expr(n.child_nodes().next().unwrap());
                ExprKind::Try(Box::new(inner))
            }
            SyntaxKind::ExprCoalesce => {
                let mut nodes = n.child_nodes();
                let (l, r) = (nodes.next().unwrap(), nodes.next().unwrap());
                let token = n.tokens().next().expect("the `??`").span(self.file);
                let between = Span {
                    lo: l.span(self.file).hi,
                    hi: r.span(self.file).lo,
                    ..token
                };
                let bare = self.src[between.lo as usize..between.hi as usize].trim() == "??";
                ExprKind::Coalesce {
                    lhs: Box::new(self.expr(l)),
                    rhs: Box::new(self.expr(r)),
                    op: if bare { between } else { token },
                    grouped: l.kind == SyntaxKind::ExprParen,
                }
            }
            SyntaxKind::ExprAssign => {
                let mut exprs = n.child_nodes().map(|c| self.expr(c));
                let place = exprs.next().unwrap();
                let value = exprs.next().unwrap();
                let op_tok = n.tokens().next().unwrap();
                // An assignment's operator starts with `<` or `>` only as `<<=` or `>>=`, the
                // adjacent `<` `<=` or `>` `>=` of parse/expr.rs `assign_op_len`.
                let op = match op_tok.kind {
                    TokenKind::Sym(Sym::Lt) => AssignOp::Shl,
                    TokenKind::Sym(Sym::Gt) => AssignOp::Shr,
                    TokenKind::Sym(Sym::Assign) => AssignOp::Set,
                    TokenKind::Sym(Sym::PlusEq) => AssignOp::Add,
                    TokenKind::Sym(Sym::MinusEq) => AssignOp::Sub,
                    TokenKind::Sym(Sym::StarEq) => AssignOp::Mul,
                    TokenKind::Sym(Sym::SlashEq) => AssignOp::Div,
                    TokenKind::Sym(Sym::PercentEq) => AssignOp::Rem,
                    TokenKind::Sym(Sym::WrapAddEq) => AssignOp::WrapAdd,
                    TokenKind::Sym(Sym::WrapSubEq) => AssignOp::WrapSub,
                    TokenKind::Sym(Sym::WrapMulEq) => AssignOp::WrapMul,
                    TokenKind::Sym(Sym::SatAddEq) => AssignOp::SatAdd,
                    TokenKind::Sym(Sym::SatSubEq) => AssignOp::SatSub,
                    TokenKind::Sym(Sym::SatMulEq) => AssignOp::SatMul,
                    TokenKind::Sym(Sym::AmpEq) => AssignOp::BitAnd,
                    TokenKind::Sym(Sym::PipeEq) => AssignOp::BitOr,
                    TokenKind::Sym(Sym::CaretEq) => AssignOp::BitXor,
                    _ => unreachable!(),
                };
                ExprKind::Assign {
                    op,
                    place: Box::new(place),
                    value: Box::new(value),
                }
            }
            SyntaxKind::ExprIf => {
                let mut nodes = n.child_nodes();
                let cond = nodes.next().unwrap();
                let then = self.block(nodes.next().unwrap());
                let els = nodes.next().map(|e| self.expr(e));
                match let_chain(cond) {
                    Some(tests) => self.tests(&tests, then, els, span),
                    None => self.test(cond, then, els, span),
                }
            }
            SyntaxKind::ExprMatch => {
                let has_amp = n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::Amp));
                let has_mut = self.has_kw(n, "mut");
                let borrow = has_amp.then_some(has_mut);
                let scrutinee_node = n.child_nodes().find(|c| c.kind != SyntaxKind::Arm).unwrap();
                let scrutinee = Box::new(self.expr(scrutinee_node));
                let arms = n
                    .child_nodes_of(SyntaxKind::Arm)
                    .map(|a| self.arm(a))
                    .collect();
                ExprKind::Match {
                    borrow,
                    scrutinee,
                    arms,
                    form: MatchForm::Match,
                }
            }
            SyntaxKind::ExprLoop => {
                let label = self.label_in(n);
                let body = self.block_in(n);
                ExprKind::Loop { label, body }
            }
            SyntaxKind::ExprWhile => {
                let label = self.label_in(n);
                let cond = n
                    .child_nodes()
                    .find(|c| c.kind != SyntaxKind::Block)
                    .unwrap();
                let body = self.block_in(n);
                let done = Expr {
                    kind: ExprKind::Break(None, None),
                    span,
                };
                if let Some(tests) = let_chain(cond) {
                    let end = body.end;
                    let kind = self.tests(&tests, body, Some(done), span);
                    let body = Block {
                        stmts: Vec::new(),
                        tail: Some(Box::new(Expr { kind, span })),
                        span,
                        end,
                    };
                    return Expr {
                        kind: ExprKind::Loop { label, body },
                        span,
                    };
                }
                match cond.kind {
                    SyntaxKind::LetCond => {
                        let (borrow, scrutinee, pattern) = self.let_cond(cond);
                        ExprKind::WhileLet {
                            label,
                            borrow,
                            scrutinee,
                            arms: Self::let_arms(pattern, body, done),
                        }
                    }
                    _ => ExprKind::While {
                        label,
                        cond: Box::new(self.expr(cond)),
                        body,
                    },
                }
            }
            SyntaxKind::ExprFor if n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::Comma)) => {
                self.for_zip(n)
            }
            SyntaxKind::ExprFor => {
                let label = self.label_in(n);
                let inclusive = n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::DotDotEq));
                let mut expr_nodes = (n.child_nodes())
                    .filter(|c| !matches!(c.kind, SyntaxKind::Block | SyntaxKind::Pattern));
                let first = self.expr(expr_nodes.next().unwrap());
                let second = expr_nodes.next().map(|c| self.expr(c));
                let mut body = self.block_in(n);
                // `for p in e { b }` is `for __for in e { let p = __for; b }` (surface.md §5).
                let var = match n.child_node(SyntaxKind::Pattern) {
                    Some(p) => {
                        let (var, bind) = self.bind_pattern("__for".to_string(), p);
                        body.stmts.insert(0, bind);
                        var
                    }
                    None => self.const_name(self.first_ident(n)),
                };
                match second {
                    Some(hi) => ExprKind::For {
                        label,
                        var,
                        lo: Box::new(first),
                        hi: Box::new(hi),
                        inclusive,
                        body,
                    },
                    None => ExprKind::ForEach {
                        label,
                        var,
                        iter: Box::new(first),
                        body,
                    },
                }
            }
            SyntaxKind::ExprFieldLoop => {
                let var = self.first_ident(n);
                let d = n.child_node(SyntaxKind::FieldDomain).unwrap();
                let one_targ = || {
                    let mut ts = self.targs_in(d).unwrap_or_default();
                    ts.pop().expect("the parser reads one type argument")
                };
                let typed = d.child_node(SyntaxKind::TArgs).is_some();
                let domain = match d.tokens().next().map(|t| self.text(t)) {
                    Some("variants") if typed => FieldDomain::Variants(one_targ()),
                    Some("fields") if typed => FieldDomain::Fields(one_targ()),
                    _ => FieldDomain::VariantFields(self.first_ident(d)),
                };
                let body = self.block_in(n);
                ExprKind::FieldLoop { var, domain, body }
            }
            SyntaxKind::ExprReflectField => {
                let base = self.expr(n.child_nodes().next().unwrap());
                ExprKind::ReflectField(Box::new(base), self.first_ident(n))
            }
            SyntaxKind::ExprReflectLit => {
                let mut ids = self.ident_toks(n);
                // `[v] {}` has no field clause: no binder and no value node.
                let clause = (n.child_nodes())
                    .find(|c| c.kind != SyntaxKind::TArgs)
                    .map(|value| {
                        let field = ids.pop().expect("the parser reads a field binder");
                        (field, Box::new(self.expr(value)))
                    });
                let variant =
                    n.tokens().next().map(|t| t.kind) == Some(TokenKind::Sym(Sym::LBracket));
                let domain = if variant {
                    FieldDomain::VariantFields(ids.swap_remove(0))
                } else {
                    let span = ids[0].span;
                    let kind = TyKind::Named {
                        path: ids,
                        args: self.targs_in(n).unwrap_or_default(),
                        region: None,
                    };
                    FieldDomain::Fields(Ty { kind, span })
                };
                ExprKind::ReflectLit { domain, clause }
            }
            SyntaxKind::ExprReflectMatch => {
                let has_amp = n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::Amp));
                let borrow = has_amp.then_some(self.has_kw(n, "mut"));
                let scrutinee_node = n.child_nodes().find(|c| c.kind != SyntaxKind::Arm).unwrap();
                let arm = n.child_node(SyntaxKind::Arm).unwrap();
                ExprKind::ReflectMatch {
                    borrow,
                    scrutinee: Box::new(self.expr(scrutinee_node)),
                    arm: Box::new(self.arm(arm)),
                }
            }
            SyntaxKind::ExprBlock => ExprKind::Block(self.block_in(n)),
            SyntaxKind::ExprWrapping => ExprKind::Wrapping(self.block_in(n)),
            SyntaxKind::ExprShield => ExprKind::Shield(self.block_in(n)),
            SyntaxKind::ExprWithin => {
                let bound = self.bound_expr(n.child_node(SyntaxKind::BoundExpr).unwrap());
                ExprKind::Within(bound, self.block_in(n))
            }
            SyntaxKind::ExprUnsafe => ExprKind::Unsafe(self.block_in(n)),
            SyntaxKind::ExprWith => self.with_body(n, self.block_in(n)),
            SyntaxKind::ExprClosure => {
                let rparams = self.rparams_in(n);
                // `|p| b` is `|__arg0| { let p = __arg0; b }`.
                let (params, binds) = self.params_apart(n);
                let ret = n.child_node(SyntaxKind::Ty).map(|t| {
                    let mut ty = self.ty(t);
                    self.close_trailing_fn(t, &mut ty);
                    ty
                });
                let row = self.row_in(n);
                let moves = (n.child_node(SyntaxKind::MoveList).into_iter())
                    .flat_map(|l| l.child_nodes_of(SyntaxKind::MoveEntry))
                    .map(|m| {
                        let guard = m.child_node(SyntaxKind::Guard).map(|g| {
                            match g.child_node(SyntaxKind::Block) {
                                Some(blk) => Guard::Block(self.block(blk)),
                                None => Guard::Canonical(self.first_ident(g)),
                            }
                        });
                        (self.first_ident(m), guard)
                    })
                    .collect();
                let body_node = n
                    .child_nodes()
                    .find(|c| {
                        !matches!(
                            c.kind,
                            SyntaxKind::FnRParams
                                | SyntaxKind::MoveList
                                | SyntaxKind::Param
                                | SyntaxKind::Ty
                                | SyntaxKind::Row
                        )
                    })
                    .unwrap();
                let mut body = Box::new(self.expr(body_node));
                if !binds.is_empty() {
                    let span = body.span;
                    let block = Block {
                        stmts: binds,
                        tail: Some(body),
                        span,
                        end: span,
                    };
                    body = Box::new(Expr {
                        kind: ExprKind::Block(block),
                        span,
                    });
                }
                ExprKind::Closure {
                    rparams,
                    params,
                    ret,
                    row,
                    body,
                    moves,
                }
            }
            SyntaxKind::ExprDyn => ExprKind::Dyn {
                mutable: self.has_kw(n, "mut"),
                closure: Box::new(self.expr(n.child_node(SyntaxKind::ExprClosure).unwrap())),
            },
            SyntaxKind::ExprOnAbort => {
                let e_node = n
                    .child_nodes()
                    .find(|c| c.kind != SyntaxKind::Guard)
                    .unwrap();
                let g_node = n.child_node(SyntaxKind::Guard).unwrap();
                let guard = if let Some(blk) = g_node.child_node(SyntaxKind::Block) {
                    Guard::Block(self.block(blk))
                } else {
                    Guard::Canonical(self.first_ident(g_node))
                };
                ExprKind::OnAbort(Box::new(self.expr(e_node)), guard)
            }
            SyntaxKind::ExprDestroy => {
                let caps = n
                    .child_node(SyntaxKind::CapArgs)
                    .map(|ca| self.cap_args(ca));
                let path = n.child_node(SyntaxKind::ExprField);
                let place = path.map_or_else(
                    || {
                        let var = self.first_ident(n);
                        Expr {
                            span: var.span,
                            kind: ExprKind::Name(var),
                        }
                    },
                    |p| self.expr(p),
                );
                ExprKind::Destroy {
                    caps,
                    place: Box::new(place),
                }
            }
            SyntaxKind::ExprForget => {
                let var = self.first_ident(n);
                ExprKind::Forget(var)
            }
            SyntaxKind::ExprDiscard => {
                let var = self.first_ident(n);
                ExprKind::Discard(var)
            }
            SyntaxKind::ExprResume => {
                let k = self.first_ident(n);
                let v = self.expr(n.child_nodes().next().unwrap());
                ExprKind::Resume(k, Box::new(v))
            }
            SyntaxKind::ExprCancel => {
                let k = self.first_ident(n);
                ExprKind::Cancel(k)
            }
            SyntaxKind::ExprPar => {
                let mut ids = self.ident_toks(n).into_iter();
                let cap = ids.next().unwrap();
                let var = ids.next().unwrap();
                let width = n
                    .child_nodes()
                    .find(|c| c.kind != SyntaxKind::Block)
                    .unwrap();
                let body = self.block_in(n);
                ExprKind::Par {
                    cap,
                    var,
                    n: Box::new(self.expr(width)),
                    body,
                }
            }
            SyntaxKind::ExprReturn => {
                let val = n.child_nodes().next().map(|e| Box::new(self.expr(e)));
                ExprKind::Return(val)
            }
            SyntaxKind::ExprBreak => {
                let label = self.label_in(n);
                let val = n.child_nodes().next().map(|e| Box::new(self.expr(e)));
                ExprKind::Break(label, val)
            }
            SyntaxKind::ExprContinue => ExprKind::Continue(self.label_in(n)),
            SyntaxKind::ExprHole => {
                let tok = n.tokens().find(|t| t.kind == TokenKind::Hole).unwrap();
                ExprKind::Hole(self.text(tok)[1..].to_string())
            }
            _ => unreachable!("unexpected expr kind {:?}", n.kind),
        };
        Expr { kind, span }
    }

    /// Marks the `fn` types a closure literal's return type `t` (node `n`) ends in, written
    /// without parentheses, as `closed`: the parser gave them no limit slot (`closure_ret_ty`).
    fn close_trailing_fn(&self, n: &Node, t: &mut Ty) {
        if n.tokens().next().map(|k| &k.kind) == Some(&TokenKind::Sym(Sym::LParen)) {
            return;
        }
        let last = n.child_nodes_of(SyntaxKind::Ty).last();
        match &mut t.kind {
            TyKind::Borrow { ty, .. } => {
                if let Some(inner) = last {
                    self.close_trailing_fn(inner, ty);
                }
            }
            TyKind::Fn { ret, closed, .. } => {
                *closed = true;
                if let (Some(r), Some(rn)) = (ret.as_deref_mut(), last) {
                    self.close_trailing_fn(rn, r);
                }
            }
            _ => {}
        }
    }

    /// Commas inside a pattern or source belong to its own node.
    fn for_zip(&self, n: &Node) -> ExprKind {
        let clauses = n
            .children
            .split(|c| matches!(c, Child::Token(t) if t.kind == TokenKind::Sym(Sym::Comma)))
            .map(|part| {
                let pattern = part
                    .iter()
                    .find_map(|c| match c {
                        Child::Token(t) if t.kind == TokenKind::Ident => {
                            Some(Pattern::Binder(self.const_name(self.ident_tok(t))))
                        }
                        Child::Node(p) if p.kind == SyntaxKind::Pattern => Some(self.pattern(p)),
                        _ => None,
                    })
                    .expect("a parsed loop binding");
                let mut operands = part.iter().filter_map(|c| match c {
                    Child::Node(e)
                        if !matches!(
                            e.kind,
                            SyntaxKind::Pattern | SyntaxKind::Block | SyntaxKind::Skipped
                        ) =>
                    {
                        Some(Box::new(self.expr(e)))
                    }
                    _ => None,
                });
                let lo = operands.next().expect("a parsed loop source");
                let dots = part.iter().find_map(|c| match c {
                    Child::Token(t) if t.kind == TokenKind::Sym(Sym::DotDot) => Some(false),
                    Child::Token(t) if t.kind == TokenKind::Sym(Sym::DotDotEq) => Some(true),
                    _ => None,
                });
                let source = match dots {
                    Some(inclusive) => ZipSource::Range {
                        lo,
                        hi: operands.next(),
                        inclusive,
                    },
                    None => ZipSource::Items(lo),
                };
                ZipClause { pattern, source }
            })
            .collect();
        ExprKind::ForZip {
            label: self.label_in(n),
            clauses,
            body: self.block_in(n),
        }
    }

    fn cap_args(&self, n: &Node) -> Vec<CapArg> {
        n.child_nodes_of(SyntaxKind::CapArg)
            .map(|c| self.cap_arg(c))
            .collect()
    }

    fn cap_arg(&self, n: &Node) -> CapArg {
        let first = self.first_ident(n).name;
        let region = n
            .tokens()
            .find(|t| t.kind == TokenKind::Kw)
            .map(|t| match self.text(t) {
                "alloc" => RegionCap::Alloc,
                "free" => RegionCap::Free,
                _ => unreachable!(),
            });
        let kind = match region {
            Some(rc) => CapArgKind::Region(first, rc),
            None => CapArgKind::Name(first),
        };
        CapArg {
            kind,
            span: n.span(self.file),
        }
    }

    fn args(&self, n: &Node) -> Vec<Expr> {
        n.child_nodes().map(|c| self.expr(c)).collect()
    }

    /// A shorthand field `g` is `g: g`, the value the local `g` at the field name's span.
    fn field_inits_in(&self, n: &Node) -> FieldInits {
        let base = (n.child_node(SyntaxKind::StructBase))
            .and_then(|b| b.child_nodes().next())
            .map(|e| Box::new(self.expr(e)));
        let fields = n
            .child_nodes_of(SyntaxKind::FieldInit)
            .map(|fi| {
                let name = self.first_ident(fi);
                let value = match fi.child_nodes().next() {
                    Some(e) => self.expr(e),
                    None => Expr {
                        span: name.span,
                        kind: ExprKind::Name(self.const_name(name.clone())),
                    },
                };
                FieldInit { name, value }
            })
            .collect();
        FieldInits { fields, base }
    }

    fn arm(&self, n: &Node) -> Arm {
        let pat_node = n.child_node(SyntaxKind::Pattern).unwrap();
        let pattern = self.pattern(pat_node);
        let guard = (n.child_node(SyntaxKind::ArmGuard))
            .and_then(|g| g.child_nodes().next())
            .map(|g| self.expr(g));
        let body_node = n
            .child_nodes()
            .find(|c| !matches!(c.kind, SyntaxKind::Pattern | SyntaxKind::ArmGuard))
            .unwrap();
        let body = self.expr(body_node);
        Arm {
            pattern,
            guard,
            body,
            span: n.span(self.file),
        }
    }

    /// `if cond { then } else { els }`, `cond` one test: a `let` or an expression.
    fn test(&self, cond: &Node, then: Block, els: Option<Expr>, span: Span) -> ExprKind {
        if cond.kind == SyntaxKind::LetCond {
            let (borrow, scrutinee, pattern) = self.let_cond(cond);
            let els = els.unwrap_or(Expr {
                kind: ExprKind::Unit,
                span,
            });
            return ExprKind::Match {
                borrow,
                scrutinee,
                arms: Self::let_arms(pattern, then, els),
                form: MatchForm::IfLet,
            };
        }
        let mut cond = self.expr(cond);
        let lets = super::chain::hoist(&mut cond);
        let kind = ExprKind::If {
            cond: Box::new(cond),
            then,
            els: els.map(Box::new),
        };
        if lets.is_empty() {
            return kind;
        }
        // `if { lets; c } …` is `{ lets; if c … }` (chain.rs `hoist`).
        ExprKind::Block(Block {
            stmts: lets,
            tail: Some(Box::new(Expr { kind, span })),
            span,
            end: super::chain::span_end(span),
        })
    }

    /// `if t₀ && t₁ && … { then } else { els }`, some `tᵢ` a `let`: `if t₀ { if t₁ { … { then } } }`.
    /// An `else` that runs nothing is written at each test, `else { els }`; any other once, behind
    /// a loop of one round that `then` leaves: `'l: loop { if t₀ { … { break 'l { then } } } break
    /// 'l { els } }`.
    fn tests(&self, tests: &[&Node], then: Block, els: Option<Expr>, span: Span) -> ExprKind {
        let nest = |mut then: Block, els: Option<&Expr>| {
            let end = then.end;
            for (i, t) in tests.iter().enumerate().rev() {
                let at = match i {
                    0 => span,
                    _ => Span {
                        hi: then.span.hi,
                        ..t.span(self.file)
                    },
                };
                let kind = self.test(t, then, els.cloned(), at);
                then = Block {
                    stmts: Vec::new(),
                    tail: Some(Box::new(Expr { kind, span: at })),
                    span: at,
                    end,
                };
            }
            *then.tail.expect("a condition has a test")
        };
        let els = match els {
            Some(e) if !runs_nothing(&e) => e,
            els => return nest(then, els.as_ref()).kind,
        };
        let n = self.cmp_temps.get();
        self.cmp_temps.set(n + 1);
        let label = Ident {
            name: format!("{ELSE}{n}"),
            span,
        };
        let leave = |v: Expr| Expr {
            span: v.span,
            kind: ExprKind::Break(Some(label.clone()), Some(Box::new(v))),
        };
        let (at, end) = (then.span, then.end);
        let then = Expr {
            kind: ExprKind::Block(then),
            span: at,
        };
        let then = Block {
            stmts: Vec::new(),
            tail: Some(Box::new(leave(then))),
            span: at,
            end,
        };
        let body = Block {
            stmts: vec![Stmt::Expr(nest(then, None))],
            tail: Some(Box::new(leave(els))),
            span,
            end,
        };
        ExprKind::Loop {
            label: Some(label),
            body,
        }
    }

    /// `let pattern = [&[mut]] scrutinee` of an `if let` or a `while let`: whether it borrows,
    /// as a `match` does (`Some(mutable)`), its scrutinee and its pattern.
    fn let_cond(&self, n: &Node) -> (Option<bool>, Box<Expr>, Pattern) {
        let has_amp = n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::Amp));
        let borrow = has_amp.then_some(self.has_kw(n, "mut"));
        let pattern = n.child_node(SyntaxKind::Pattern).unwrap();
        let scrutinee = (n.child_nodes())
            .find(|c| c.kind != SyntaxKind::Pattern)
            .unwrap();
        (
            borrow,
            Box::new(self.expr(scrutinee)),
            self.pattern(pattern),
        )
    }

    /// The arms an `if let` or a `while let` is a `match` of: `pattern => { then }`, and `_ =>
    /// els`, its `_` at `els`.
    fn let_arms(pattern: Pattern, then: Block, els: Expr) -> Vec<Arm> {
        let hit = Span {
            hi: then.span.hi,
            ..pattern.span()
        };
        let body = Expr {
            span: then.span,
            kind: ExprKind::Block(then),
        };
        let miss = Arm {
            pattern: Pattern::Wildcard(els.span),
            guard: None,
            span: els.span,
            body: els,
        };
        vec![
            Arm {
                pattern,
                guard: None,
                body,
                span: hit,
            },
            miss,
        ]
    }

    pub(super) fn pattern(&self, n: &Node) -> Pattern {
        if let Some(rest) = n.child_node(SyntaxKind::PatRest) {
            return Self::rest_pattern(None, rest, rest.span(self.file));
        }
        let mut alts: Vec<Pattern> = n
            .child_nodes_of(SyntaxKind::PatternAlt)
            .map(|a| self.pattern_alt(a))
            .collect();
        if alts.len() == 1 {
            alts.pop().unwrap()
        } else {
            Pattern::Or(alts, n.span(self.file))
        }
    }

    /// An array pattern's `..` (`rest`), bound by `binder`: a segment of `n` elements when it
    /// writes `[n]`, else the rest.
    fn rest_pattern(binder: Option<Ident>, rest: &Node, span: Span) -> Pattern {
        let width = rest.tokens().find_map(|t| match t.kind {
            TokenKind::Int(n, _) => Some(n),
            _ => None,
        });
        match width {
            Some(width) => Pattern::Segment {
                binder,
                width,
                span,
            },
            None => Pattern::Rest(binder, span),
        }
    }

    /// The pattern a lone name is (surface.md §5): `_`, `true` or `false`, a variant when it
    /// starts with an uppercase letter, any other a binder.
    fn name_pattern(&self, id: Ident) -> Pattern {
        let id = self.const_name(id);
        match id.name.as_str() {
            "_" => Pattern::Wildcard(id.span),
            "true" | "false" => Pattern::Bool(id.name == "true", id.span),
            name if super::starts_upper(name) => Pattern::Variant {
                span: id.span,
                path: vec![id],
                args: None,
            },
            _ => Pattern::Binder(id),
        }
    }

    fn pattern_alt(&self, n: &Node) -> Pattern {
        let span = n.span(self.file);
        let first = n.tokens().next().unwrap();
        // `&p`, and `&&p` as `& &p`.
        if let TokenKind::Sym(amp @ (Sym::Amp | Sym::AndAnd)) = first.kind
            && let Some(alt) = n.child_node(SyntaxKind::PatternAlt)
        {
            let inner = Box::new(self.pattern_alt(alt));
            let once = match amp {
                Sym::AndAnd => Pattern::Ref(
                    inner,
                    Span {
                        lo: span.lo + 1,
                        ..span
                    },
                ),
                _ => return Pattern::Ref(inner, span),
            };
            return Pattern::Ref(Box::new(once), span);
        }
        if first.kind == TokenKind::Sym(Sym::LParen) {
            let mut parts: Vec<Pattern> = n
                .child_nodes_of(SyntaxKind::Pattern)
                .map(|p| self.pattern(p))
                .collect();
            // `(p)`, no comma: `p` grouped, as `x @ (a | b)` needs.
            if parts.len() == 1 && !n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::Comma)) {
                return parts.pop().expect("one part");
            }
            return Pattern::Tuple(parts, span);
        }
        if first.kind == TokenKind::Sym(Sym::LBracket) {
            // `[v](p)`: its names are the node's own tokens.
            let mut ids = self.ident_toks(n).into_iter();
            if let Some(variant) = ids.next() {
                return Pattern::Reflect {
                    variant,
                    binder: ids.next(),
                    span,
                };
            }
            let mut parts: Vec<Pattern> = n
                .child_nodes_of(SyntaxKind::Pattern)
                .map(|p| self.pattern(p))
                .collect();
            // `[v]`, one lowercase name: a variant binder's pattern where `v` is one, else the
            // array pattern `[v]` (`pattern.rs`).
            let comma = n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::Comma));
            if let [Pattern::Binder(_)] = parts.as_slice()
                && !comma
            {
                let Some(Pattern::Binder(variant)) = parts.pop() else {
                    unreachable!("one binder")
                };
                return Pattern::Reflect {
                    variant,
                    binder: None,
                    span,
                };
            }
            return Pattern::Array(parts, span);
        }
        // `x @ ..` or `x @ ..[n]`, an array pattern's rest or segment bound (`array_elem`).
        if let Some(rest) = n.child_node(SyntaxKind::PatRest) {
            return Self::rest_pattern(Some(self.first_ident(n)), rest, span);
        }
        // A struct pattern's `..` is after its `{`.
        if let Some(dots) = n.tokens().position(|t| {
            matches!(
                t.kind,
                TokenKind::Sym(Sym::DotDot | Sym::DotDotEq | Sym::LBrace)
            )
        }) && n.tokens().nth(dots).map(|t| t.kind) != Some(TokenKind::Sym(Sym::LBrace))
        {
            let toks: Vec<_> = n.tokens().collect();
            let end = |ts: &[&Token]| (!ts.is_empty()).then(|| Box::new(self.range_end(ts, span)));
            return Pattern::Range {
                lo: end(&toks[..dots]),
                hi: end(&toks[dots + 1..]),
                inclusive: toks[dots].kind == TokenKind::Sym(Sym::DotDotEq),
                span,
            };
        }
        if let Some(alt) = n.child_node(SyntaxKind::PatternAlt) {
            let id = self.const_name(self.first_ident(n));
            return Pattern::At(id, Box::new(self.pattern_alt(alt)), span);
        }
        // The lexer checked every escape of a string and reported a bad byte-string character.
        if first.kind == TokenKind::Str {
            let text = unquote(self.text(first));
            let s = crate::syntax::decode_str(text).expect("the lexer checks string escapes");
            return Pattern::Str(s, span);
        }
        if first.kind == TokenKind::ByteStr {
            let text = self.text(first);
            let b = crate::syntax::decode_bytes(&text[2..text.len() - 1]).unwrap_or_default();
            return Pattern::ByteStr(b, span);
        }
        if matches!(
            first.kind,
            TokenKind::Int(..) | TokenKind::Char(_) | TokenKind::Sym(Sym::Minus)
        ) {
            let toks: Vec<_> = n.tokens().collect();
            return self.literal_pattern(&toks, span);
        }
        if first.kind == TokenKind::Kw {
            let at = first.span(self.file);
            return match self.text(first) {
                "_" => Pattern::Wildcard(at),
                b => Pattern::Bool(b == "true", at),
            };
        }
        if n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::LBrace)) {
            let fields = n
                .child_nodes_of(SyntaxKind::PatField)
                .map(|f| {
                    let name = self.first_ident(f);
                    let pat = match f.child_node(SyntaxKind::Pattern) {
                        Some(p) => self.pattern(p),
                        None => Pattern::Binder(self.const_name(name.clone())),
                    };
                    (name, pat)
                })
                .collect();
            return Pattern::Struct {
                path: self.ident_toks(n),
                fields,
                rest: n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::DotDot)),
                span,
            };
        }
        let has_parens = n.tokens().any(|t| t.kind == TokenKind::Sym(Sym::LParen));
        let ids = self.ident_toks(n);
        if ids.len() == 1 && !has_parens {
            return self.name_pattern(ids.into_iter().next().unwrap());
        }
        let args = has_parens.then(|| {
            n.child_nodes_of(SyntaxKind::Pattern)
                .map(|p| self.pattern(p))
                .collect()
        });
        Pattern::Variant {
            path: ids,
            args,
            span,
        }
    }

    /// A range's end from its tokens: a literal, or the path of a `const`.
    fn range_end(&self, toks: &[&Token], span: Span) -> Pattern {
        let path: Vec<Ident> = (toks.iter())
            .filter(|t| t.kind == TokenKind::Ident)
            .map(|t| self.ident_tok(t))
            .collect();
        // A name alone may be a `const` of the block around it.
        let path = match <[Ident; 1]>::try_from(path) {
            Ok([one]) => vec![self.const_name(one)],
            Err(path) => path,
        };
        let (Some(first), Some(last)) = (path.first(), path.last()) else {
            return self.literal_pattern(toks, span);
        };
        Pattern::Variant {
            span: Span {
                hi: last.span.hi,
                ..first.span
            },
            path,
            args: None,
        }
    }

    /// An integer, byte or `char` literal pattern, or `-` and an integer, from its tokens: the
    /// parser's `range_end` takes two only as `-` and an integer.
    fn literal_pattern(&self, toks: &[&Token], span: Span) -> Pattern {
        let at = |t: &Token| t.span(self.file);
        let (Some(first), Some(last)) = (toks.first(), toks.last()) else {
            return Pattern::Wildcard(span);
        };
        let lit = Span {
            hi: at(last).hi,
            ..at(first)
        };
        match (toks.len(), last.kind) {
            (1, TokenKind::Char(c)) => Pattern::Char(c, lit),
            (1, TokenKind::Int(u, suf)) => Pattern::Int(i128::from(u), suf, lit),
            (2, TokenKind::Int(u, suf)) => Pattern::Int(-i128::from(u), suf, lit),
            _ => Pattern::Wildcard(span),
        }
    }
}
