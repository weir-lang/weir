//! The expression grammar: blocks, statements, operators by precedence, and every expression
//! form, with the lookahead that tells a type argument list from a comparison.

use super::*;

/// Whether the `<` at token `at` starts a `<ty, …>` list whose closing `>` is followed by `(`,
/// `[`, `{`, or at end of expression for bare `None<Int>`: what a name before the `<` asks to
/// tell type arguments from a comparison, and the printer to keep its comparisons apart from
/// them (`separate_comparisons`).
fn opens_type_args(toks: &[(Tok, Span)], at: usize, bare_variant_ok: bool) -> bool {
    let mut i = at;
    let mut depth = 0i32;
    let mut brace_depth = 0i32;
    // The parentheses and brackets open inside the candidate list (`fn(A) -> B`,
    // `Simd[4] T`), by position; a closer of one opened before the `<` ends the expression
    // the `<` compares in.
    let mut open: Vec<usize> = Vec::new();
    // Whether a `fn` type's limit (`within B`) has started, whose components write braces.
    let mut limited = false;
    let word = |i: usize| match toks.get(i) {
        Some((Tok::Ident(w), _)) => w.as_str(),
        _ => "",
    };
    while i < toks.len() {
        match &toks[i].0 {
            Tok::Sym(Sym::Lt) if brace_depth == 0 => depth += 1,
            Tok::Sym(Sym::Gt) if brace_depth == 0 => {
                depth -= 1;
                // A list closing inside a parenthesis it opened is a comparison there
                // (`a < (() > ())`).
                if depth == 0 && !open.is_empty() {
                    return false;
                }
                if depth == 0 {
                    let next = &toks[(i + 1).min(toks.len() - 1)].0;
                    if matches!(next, Tok::Sym(Sym::LParen | Sym::LBracket | Sym::LBrace)) {
                        return true;
                    }
                    if !bare_variant_ok {
                        return false;
                    }
                    return matches!(
                        next,
                        Tok::Sym(
                            Sym::Semi
                                | Sym::Comma
                                | Sym::RParen
                                | Sym::RBrace
                                | Sym::RBracket
                                | Sym::Assign
                                | Sym::EqEq
                                | Sym::Le
                                | Sym::Ge
                                | Sym::Plus
                                | Sym::Minus
                                | Sym::WrapAdd
                                | Sym::WrapSub
                                | Sym::WrapMul
                        ) | Tok::Eof
                    ) || matches!(next, Tok::Ident(w) if w == "on_abort" || w == "else");
                }
            }
            Tok::Sym(Sym::LBrace) => {
                // The three braces a type writes: a borrow's origins (`&{v[i]} T`), a
                // limit's components (`within ground {halt}`) and, in a `fn` type's `[…]`,
                // a capability's bound (`fn[l: Log {log: tail} row {}]`). The `<` is before
                // `i`, so `i - 1` is a token.
                let amp = i - 1 - usize::from(word(i - 1) == "mut");
                let origins = toks[amp].0 == Tok::Sym(Sym::Amp);
                let limit =
                    limited && matches!(word(i - 1), "only" | "except" | "ground" | "edges");
                let bound = open
                    .last()
                    .is_some_and(|&p| toks[p].0 == Tok::Sym(Sym::LBracket) && word(p - 1) == "fn");
                if !(origins || limit || bound) {
                    return false;
                }
                brace_depth += 1;
            }
            Tok::Sym(Sym::RBrace) if brace_depth > 0 => brace_depth -= 1,
            Tok::Sym(Sym::LParen | Sym::LBracket) => open.push(i),
            Tok::Sym(Sym::RParen | Sym::RBracket) if open.pop().is_none() => return false,
            Tok::Ident(w) if w == "within" => limited = true,
            // No type writes a literal outside `[…]` (`Simd[4] T`, `Array[n] T`): one here is an
            // operand of a comparison (`x < 7, f: y > { … }`).
            Tok::Int(_) | Tok::IntLit(..) | Tok::FloatLit(..) | Tok::Char(_) | Tok::Str(_)
                if open.is_empty() && brace_depth == 0 =>
            {
                return false;
            }
            // A branded owner's `;` (`Pool[r;]`) is inside the list.
            Tok::Sym(Sym::Semi) if brand_semi(toks, i) => {}
            Tok::Sym(Sym::Semi | Sym::RBrace) | Tok::Eof => return false,
            _ => {}
        }
        i += 1;
    }
    false
}

/// Whether the `;` at token `i` ends a brand: `Tracked[r;` or `Pool[r;` (`owner_ty`).
fn brand_semi(toks: &[(Tok, Span)], i: usize) -> bool {
    let tok = |k: usize| i.checked_sub(k).map(|j| &toks[j].0);
    tok(1).is_some_and(|t| t.name().is_some())
        && matches!(tok(2), Some(Tok::Sym(Sym::LBracket)))
        && matches!(tok(3), Some(Tok::Ident(w)) if w == "Tracked" || w == "Pool")
}

/// Puts in parentheses each name in the item `text` holds from byte `from` on that a comparison
/// has before a `<` which would read as type arguments: `f((a) < b, c > (d))`. `text` is
/// printed Core W, where a comparison has a space before its `<` and a type list none.
pub(crate) fn separate_comparisons(text: &mut String, from: usize) {
    if !compares_both_ways(&text[from..]) {
        return;
    }
    let Ok(toks) = lex(&text[from..], FileId::OUTSIDE) else {
        return;
    };
    // From the last, so the bytes before each stay where their tokens say.
    for i in (1..toks.len()).rev() {
        let (name, at) = &toks[i - 1];
        let dot = |k: usize| i >= k && toks[i - k].0 == Tok::Sym(Sym::Dot);
        // A field (`x.f`, not the bound `0..a`) takes no type arguments, nor does an uppercase
        // name here: a `const`'s, since a variable's is printed in parentheses.
        let field = dot(2) && !dot(3);
        let variable =
            (name.name()).is_some_and(|n| !n.starts_with(|c: char| c.is_ascii_uppercase()));
        if toks[i].0 == Tok::Sym(Sym::Lt)
            && at.hi < toks[i].1.lo
            && variable
            && !field
            && opens_type_args(&toks, i, false)
        {
            text.insert(from + at.hi as usize, ')');
            text.insert(from + at.lo as usize, '(');
        }
    }
}

/// Whether a statement of `text`, printed Core W, holds a `<` comparison and a `>` one after it:
/// only then can the two read as a type list, which no `;` at a line's end is in.
fn compares_both_ways(text: &str) -> bool {
    let b = text.as_bytes();
    let spaced = |i: usize| i > 0 && b[i - 1] == b' ' && b.get(i + 1) == Some(&b' ');
    let mut less = false;
    for (i, c) in text.match_indices(['<', '>', ';']) {
        match c {
            "<" => less |= spaced(i),
            ">" if less && spaced(i) => return true,
            ";" if b.get(i + 1) == Some(&b'\n') => less = false,
            _ => {}
        }
    }
    false
}

impl Parser {
    fn has_expr_type_args(&self, bare_variant_ok: bool) -> bool {
        self.is_sym(Sym::Lt) && opens_type_args(&self.toks, self.pos, bare_variant_ok)
    }

    pub(super) fn block(&mut self) -> PResult<Block> {
        self.nested(Self::block_inner)
    }

    fn block_inner(&mut self) -> PResult<Block> {
        let start = self.span();
        self.expect_sym(Sym::LBrace)?;
        let mut stmts = Vec::new();
        let mut tail = None;
        let end = loop {
            let at = self.span();
            if self.eat_sym(Sym::RBrace) {
                break at;
            }
            if self.eat_kw("let") {
                let name = self.named(NameRole::Decl)?;
                let (ty, ty_span) = if self.eat_sym(Sym::Colon) {
                    let (t, s) = self.spanned_ty()?;
                    (Some(t), s)
                } else {
                    (None, Span::default())
                };
                self.expect_sym(Sym::Assign)?;
                let init = self.expr()?;
                self.expect_sym(Sym::Semi)?;
                stmts.push(Stmt::Let {
                    name,
                    ty,
                    ty_span,
                    init,
                    span: self.close(at),
                });
                continue;
            }
            let e = self.assign_expr()?;
            if self.eat_sym(Sym::Semi) {
                stmts.push(Stmt::Expr(e));
            } else {
                let end = self.span();
                self.expect_sym(Sym::RBrace)?;
                tail = Some(Box::new(e));
                break end;
            }
        };
        let id = self.block_id();
        Ok(Block {
            stmts,
            tail,
            span: self.close(start),
            end,
            id,
        })
    }

    pub(super) fn expr(&mut self) -> PResult<Expr> {
        self.nested(Self::expr_inner)
    }

    /// An expression, or `place = e` where a statement or a `match` arm body may assign.
    fn assign_expr(&mut self) -> PResult<Expr> {
        let e = self.expr()?;
        if !self.eat_sym(Sym::Assign) {
            return Ok(e);
        }
        let rhs = self.expr()?;
        let span = self.close(e.span);
        Ok(self.mk(ExprKind::Assign(Box::new(e), Box::new(rhs)), span))
    }

    fn expr_inner(&mut self) -> PResult<Expr> {
        let mut e = self.cmp()?;
        let mut levels = 0;
        while self.eat_kw("on_abort") {
            self.descend()?;
            levels += 1;
            let guard = if self.is_sym(Sym::LBrace) {
                Guard::Block(self.block()?)
            } else {
                let at = self.span();
                let name = self.ident()?;
                Guard::Canonical(name, self.close(at))
            };
            let span = self.close(e.span);
            e = self.mk(ExprKind::OnAbort(Box::new(e), guard), span);
        }
        self.depth -= levels;
        Ok(e)
    }

    fn cmp(&mut self) -> PResult<Expr> {
        let lhs = self.add()?;
        let op = match self.peek() {
            Tok::Sym(Sym::Lt) => BinOp::Lt,
            Tok::Sym(Sym::Gt) => BinOp::Gt,
            Tok::Sym(Sym::Le) => BinOp::Le,
            Tok::Sym(Sym::Ge) => BinOp::Ge,
            Tok::Sym(Sym::EqEq) => BinOp::Eq,
            _ => return Ok(lhs),
        };
        self.bump();
        let rhs = self.nested(Self::add)?;
        let span = self.close(lhs.span);
        Ok(self.mk(ExprKind::Binary(op, Box::new(lhs), Box::new(rhs)), span))
    }

    fn add(&mut self) -> PResult<Expr> {
        let mut lhs = self.mul()?;
        let mut levels = 0;
        loop {
            let op = match self.peek() {
                Tok::Sym(Sym::Plus) => {
                    return self.err(
                        "Core W has no `+`: write `+%` to wrap, `add[p](a, b)` to trap, or `add_proved(a, b)`",
                    );
                }
                Tok::Sym(Sym::Minus) => {
                    return self.err(
                        "Core W has no `-`: write `-%` to wrap, `sub[p](a, b)` to trap, or `sub_proved(a, b)`",
                    );
                }
                Tok::Sym(Sym::WrapAdd) => BinOp::WrapAdd,
                Tok::Sym(Sym::WrapSub) => BinOp::WrapSub,
                _ => break,
            };
            self.descend()?;
            levels += 1;
            self.bump();
            let rhs = self.mul()?;
            let span = self.close(lhs.span);
            lhs = self.mk(ExprKind::Binary(op, Box::new(lhs), Box::new(rhs)), span);
        }
        self.depth -= levels;
        Ok(lhs)
    }

    fn mul(&mut self) -> PResult<Expr> {
        let mut lhs = self.unary()?;
        let mut levels = 0;
        while self.eat_sym(Sym::WrapMul) {
            self.descend()?;
            levels += 1;
            let rhs = self.unary()?;
            let span = self.close(lhs.span);
            lhs = self.mk(
                ExprKind::Binary(BinOp::WrapMul, Box::new(lhs), Box::new(rhs)),
                span,
            );
        }
        self.depth -= levels;
        Ok(lhs)
    }

    fn unary(&mut self) -> PResult<Expr> {
        let start = self.span();
        if self.eat_sym(Sym::Amp) {
            let m = self.mutability();
            let e = self.nested(Self::unary)?;
            let span = self.close(start);
            return Ok(self.mk(ExprKind::Borrow(m, Box::new(e)), span));
        }
        if self.eat_sym(Sym::Star) {
            // `*[pa] g`: no expression starts with `[`, so a bracket here is a capability list.
            let caps = self.opt_list(Sym::LBracket, Sym::RBracket, Self::cap_arg)?;
            let e = self.nested(Self::unary)?;
            let span = self.close(start);
            return Ok(self.mk(ExprKind::Deref(Box::new(e), caps), span));
        }
        let mut e = self.primary()?;
        let mut levels = 0;
        while self.is_sym(Sym::Dot)
            && (self.name_at(1) || matches!(self.peek_at(1), Tok::Sym(Sym::LBracket)))
        {
            self.descend()?;
            levels += 1;
            self.bump();
            if self.eat_sym(Sym::LBracket) {
                let f = self.named(NameRole::Ref)?;
                self.expect_sym(Sym::RBracket)?;
                let span = self.close(e.span);
                e = self.mk(ExprKind::ReflectField(Box::new(e), f), span);
                continue;
            }
            let raw = self.is_raw();
            let f = self.named(NameRole::Field)?;
            let span = self.close(e.span);
            let kind = match (&e.kind, f.as_str()) {
                (ExprKind::Var(b), "name" | "index")
                    if !raw && self.comptime.iter().any(|(c, _)| c == b) =>
                {
                    let b = b.clone();
                    ExprKind::Reflect(if f == "name" {
                        ReflectQuery::Name(b)
                    } else {
                        ReflectQuery::Index(b)
                    })
                }
                _ => ExprKind::Field(Box::new(e), f),
            };
            e = self.mk(kind, span);
        }
        self.depth -= levels;
        Ok(e)
    }

    /// `( e )`.
    fn paren_expr(&mut self) -> PResult<Expr> {
        self.expect_sym(Sym::LParen)?;
        let e = self.expr()?;
        self.expect_sym(Sym::RParen)?;
        Ok(e)
    }

    fn field_inits(&mut self) -> PResult<Vec<FieldInit>> {
        self.comma_list(Sym::LBrace, Sym::RBrace, |p| {
            let at = p.span();
            let name = p.ident()?;
            let span = p.close(at);
            p.expect_sym(Sym::Colon)?;
            Ok(FieldInit {
                name,
                span,
                value: p.expr()?,
            })
        })
    }

    fn with_rest(&mut self) -> PResult<ExprKind> {
        // `with r { … }`: activation of region owner `r`.
        if matches!(self.peek_at(1), Tok::Sym(Sym::LBrace)) {
            let region = self.named(NameRole::Ref)?;
            return Ok(ExprKind::Activate {
                region,
                body: self.block()?,
            });
        }
        let cap = self.named(NameRole::Bind)?;
        self.expect_sym(Sym::Assign)?;
        let handler_at = self.span();
        let canon = self.is_kw("canon") && self.name_at(1);
        let handler = self.ident()?;
        let handler_span = self.close(handler_at);
        if canon {
            let effect_at = self.span();
            let effect = self.named(NameRole::Header)?;
            let effect_span = self.close(effect_at);
            let targs = self.type_args_spanned()?;
            let caps = self.opt_list(Sym::LBracket, Sym::RBracket, Self::cap_arg)?;
            return Ok(ExprKind::WithCanon {
                cap,
                effect,
                effect_span,
                targs,
                caps,
                body: self.block()?,
            });
        }
        let targs = self.type_args_spanned()?;
        let caps = self.opt_list(Sym::LBracket, Sym::RBracket, Self::cap_arg)?;
        let args = self.opt_list(Sym::LParen, Sym::RParen, Self::expr)?;
        Ok(ExprKind::With {
            cap,
            handler,
            handler_span,
            targs,
            caps,
            args,
            body: self.block()?,
        })
    }

    fn primary(&mut self) -> PResult<Expr> {
        let start = self.span();
        let at = self.toks[self.pos].1;
        let tok = if matches!(
            self.peek(),
            Tok::Int(_)
                | Tok::IntLit(..)
                | Tok::FloatLit(..)
                | Tok::Char(_)
                | Tok::Str(_)
                | Tok::ByteStr(_)
                | Tok::Ident(_)
                | Tok::Raw(_)
                | Tok::Hole(_)
        ) {
            self.take()
        } else {
            self.peek().clone()
        };
        let kind = match tok {
            Tok::Int(n) => ExprKind::Int(n),
            Tok::IntLit(n, s) => ExprKind::IntLit(n, s),
            Tok::FloatLit(s, t) => ExprKind::FloatLit(s.into(), t),
            Tok::Char(c) => ExprKind::Char(c),
            Tok::Str(s) => ExprKind::Str(s),
            Tok::ByteStr(b) => ExprKind::ByteStr(b),
            Tok::Sym(Sym::LParen) if *self.peek_at(1) == Tok::Sym(Sym::RParen) => {
                self.bump();
                self.bump();
                ExprKind::Unit
            }
            // `(e)` or `(p = e)`: a parenthesised assignment is a value, of type `Unit`.
            Tok::Sym(Sym::LParen) => {
                self.bump();
                let e = self.assign_expr()?;
                self.expect_sym(Sym::RParen)?;
                return Ok(e);
            }
            Tok::Hole(h) => {
                let ty = if self.eat_sym(Sym::Colon) {
                    let at = self.span();
                    let t = self.ty()?;
                    Some((t, self.close(at)))
                } else {
                    None
                };
                ExprKind::Hole(h, ty)
            }
            Tok::Sym(Sym::LBrace) => ExprKind::Block(self.block()?),
            // `[v] { [f]: e }` and `[v] {}` are reflected literals; any other `[e, …]` an array
            // (R-Array).
            Tok::Sym(Sym::LBracket)
                if !(self.name_at(1)
                    && *self.peek_at(2) == Tok::Sym(Sym::RBracket)
                    && *self.peek_at(3) == Tok::Sym(Sym::LBrace)
                    && matches!(self.peek_at(4), Tok::Sym(Sym::LBracket | Sym::RBrace))) =>
            {
                ExprKind::ArrayLit(self.comma_list(Sym::LBracket, Sym::RBracket, Self::expr)?)
            }
            Tok::Sym(Sym::LBracket) => {
                self.bump();
                let vstart = self.span();
                let v = self.named(NameRole::Ref)?;
                let vspan = self.close(vstart);
                self.expect_sym(Sym::RBracket)?;
                self.reflect_lit_rest(LoopDomain::VariantFields(v, vspan))?
            }
            Tok::Sym(Sym::Pipe) => self.closure_rest(Vec::new(), Vec::new())?,
            Tok::Raw(id) => self.name_rest(id, start, at)?,
            Tok::Ident(id) => match id.as_str() {
                "for" if self.is_sym(Sym::Lt) => {
                    let rparams = self.region_binders(NameRole::Decl)?;
                    let caps = self.opt_list(Sym::LBracket, Sym::RBracket, Self::cap_param)?;
                    self.closure_rest(rparams, caps)?
                }
                "fn" if self.is_sym(Sym::LBracket) => {
                    let caps = self.comma_list(Sym::LBracket, Sym::RBracket, Self::cap_param)?;
                    self.closure_rest(Vec::new(), caps)?
                }
                "move" if self.is_sym(Sym::LParen) => {
                    let moves = self.comma_list(Sym::LParen, Sym::RParen, Self::moved)?;
                    let mut k = self.closure_rest(Vec::new(), Vec::new())?;
                    if let ExprKind::Closure { moves: m, .. } = &mut k {
                        *m = moves;
                    }
                    k
                }
                "true" | "false" => ExprKind::Bool(id == "true"),
                "uninit" => ExprKind::Uninit,
                "if" => return self.if_chain(start),
                "with" => self.with_rest()?,
                "discard" => ExprKind::Discard(self.named(NameRole::Ref)?),
                "forget" => ExprKind::Forget(self.named(NameRole::Ref)?),
                "destroy" => ExprKind::Destroy {
                    caps: self
                        .is_sym(Sym::LBracket)
                        .then(|| self.comma_list(Sym::LBracket, Sym::RBracket, Self::cap_arg))
                        .transpose()?,
                    var: self.named(NameRole::Ref)?,
                },
                "event" => ExprKind::Event(Box::new(self.paren_expr()?)),
                "loop" => ExprKind::Loop(self.opt_label(), self.block()?),
                "for" => self.for_rest()?,
                "return" => ExprKind::Return(self.exit_operand()?),
                "break" => ExprKind::Break(self.opt_label(), self.exit_operand()?),
                "continue" => ExprKind::Continue(self.opt_label()),
                "shield" => ExprKind::Shield(self.block()?),
                "within" if self.name_at(0) => {
                    let b = self.bound_expr()?;
                    ExprKind::Within(b, self.block()?)
                }
                "unsafe" => {
                    self.unsafes.push(self.close(start));
                    ExprKind::Unsafe(self.block()?)
                }
                "par" if self.eat_sym(Sym::LBracket) => {
                    let cap_span = self.span();
                    let cap = self.ident()?;
                    let cap_span = self.close(cap_span);
                    self.expect_sym(Sym::RBracket)?;
                    let var = self.named(NameRole::Bind)?;
                    self.expect_kw("in")?;
                    if !self.eat(matches!(self.peek(), Tok::Int(0))) {
                        return self.expected("`0` (a `par` range starts at 0)");
                    }
                    self.expect_sym(Sym::Dot)?;
                    self.expect_sym(Sym::Dot)?;
                    let n = Box::new(self.nested(Self::cmp)?);
                    let body = self.block()?;
                    ExprKind::Par {
                        cap,
                        cap_span,
                        var,
                        n,
                        body,
                    }
                }
                "resume" => {
                    let k = self.named(NameRole::Ref)?;
                    ExprKind::Resume(k, Box::new(self.paren_expr()?))
                }
                "cancel" => ExprKind::Cancel(self.named(NameRole::Ref)?),
                "abort" => ExprKind::Abort(Box::new(self.paren_expr()?)),
                "dyn" => {
                    self.expect_sym(Sym::LBracket)?;
                    let cap = self.cap_arg()?;
                    self.expect_sym(Sym::RBracket)?;
                    let mutability = Mutability::of(self.eat_kw("mut"));
                    let holds = DynHolds::of(self.eat_sym(Sym::Amp));
                    let closure = self.nested(Self::primary)?;
                    if !matches!(closure.kind, ExprKind::Closure { .. }) {
                        return self.err("`dyn[c]` boxes a closure literal");
                    }
                    ExprKind::Dyn {
                        cap,
                        mutability,
                        holds,
                        closure: Box::new(closure),
                    }
                }
                "new" => {
                    self.expect_sym(Sym::LBracket)?;
                    let cap = self.cap_arg()?;
                    self.expect_sym(Sym::RBracket)?;
                    // `new[c] (e)`: any value, boxed as it is.
                    let (name, targs, init) = if self.is_sym(Sym::LParen) {
                        let value = Box::new(self.paren_expr()?);
                        (String::new(), Vec::new(), NewInit::Value(value))
                    } else {
                        let name = self.named(NameRole::Ref)?;
                        let targs = self.type_args_spanned()?;
                        let init = if self.is_sym(Sym::LBrace) {
                            NewInit::Struct(self.field_inits()?)
                        } else if self.is_sym(Sym::LParen) {
                            NewInit::Variant(Some(self.comma_list(
                                Sym::LParen,
                                Sym::RParen,
                                Self::expr,
                            )?))
                        } else {
                            NewInit::Variant(None)
                        };
                        (name, targs, init)
                    };
                    ExprKind::New {
                        cap,
                        name,
                        targs,
                        init,
                    }
                }
                "match" => self.match_rest()?,
                "comptime" if self.is_kw("for") => self.field_loop_rest()?,
                "comptime" if self.is_kw("match") => self.reflect_match_rest()?,
                "type_name" if self.is_sym(Sym::Lt) => {
                    self.expect_sym(Sym::Lt)?;
                    let ts = self.span();
                    let t = self.ty()?;
                    let ts = self.close(ts);
                    self.expect_sym(Sym::Gt)?;
                    self.expect_sym(Sym::LParen)?;
                    self.expect_sym(Sym::RParen)?;
                    ExprKind::Reflect(ReflectQuery::TypeName(t, ts))
                }
                _ => self.name_rest(id, start, at)?,
            },
            _ => return self.expected("expression"),
        };
        let span = self.close(start);
        Ok(self.mk(kind, span))
    }

    /// The expression name `id` starts, read at `start` (`at` file-absolute): a literal of the
    /// type `id`, a perform, a call, a `const` or a variable.
    fn name_rest(&mut self, id: String, start: Span, at: Span) -> PResult<ExprKind> {
        self.record(at, NameRole::Ref);
        // A `const`'s name before `{` or `<` is a use, never a literal or type arguments:
        // `if FLAG { … }`, `i < N`.
        let konst = self.consts.contains(&id);
        let upper = !konst && id.starts_with(|c: char| c.is_ascii_uppercase());
        let targs = if !konst && self.has_expr_type_args(upper) {
            self.type_args_spanned()?
        } else {
            Vec::new()
        };
        if upper && self.is_sym(Sym::LBrace) && *self.peek_at(1) == Tok::Sym(Sym::LBracket) {
            let t = Ty::Named(id.into(), None, targs.into_iter().map(|(t, _)| t).collect());
            return self.reflect_lit_rest(LoopDomain::Fields(t, self.close(start)));
        }
        // No block starts `{ f:`, so a struct literal of any name does.
        let fields = self.name_at(1) && *self.peek_at(2) == Tok::Sym(Sym::Colon);
        if (upper || fields) && self.is_sym(Sym::LBrace) {
            return Ok(ExprKind::StructLit(id, targs, self.field_inits()?));
        }
        if targs.is_empty()
            && self.is_sym(Sym::Dot)
            && self.name_at(1)
            && matches!(self.peek_at(2), Tok::Sym(Sym::LParen))
        {
            self.bump();
            return Ok(ExprKind::Perform {
                cap: id,
                op: self.named(NameRole::Op)?,
                args: self.comma_list(Sym::LParen, Sym::RParen, Self::expr)?,
            });
        }
        if self.is_sym(Sym::LBracket) || self.is_sym(Sym::LParen) || !targs.is_empty() {
            let caps = self.opt_list(Sym::LBracket, Sym::RBracket, Self::cap_arg)?;
            let bare = !targs.is_empty() && caps.is_empty() && !self.is_sym(Sym::LParen);
            return Ok(ExprKind::Call {
                callee: id,
                targs,
                caps,
                args: match bare {
                    true => Vec::new(),
                    false => self.comma_list(Sym::LParen, Sym::RParen, Self::expr)?,
                },
            });
        }
        Ok(match konst {
            true => ExprKind::Const(id, None),
            false => ExprKind::Var(id),
        })
    }

    /// `if c { … } else if … else { … }` after the first `if`; parsed as a loop so a long
    /// chain costs no parser recursion, then folded into nested `If`s, one nesting level per arm.
    fn if_chain(&mut self, start: Span) -> PResult<Expr> {
        let mut arms = Vec::new();
        let mut arm_start = start;
        let mut levels = 0;
        let mut els = loop {
            let cond = self.nested(Self::cmp)?;
            let then = self.block()?;
            self.expect_kw("else")?;
            arms.push((arm_start, cond, then));
            if !self.is_kw("if") {
                break self.block()?;
            }
            self.descend()?;
            levels += 1;
            arm_start = self.span();
            self.bump();
        };
        self.depth -= levels;
        loop {
            let (s, cond, then) = arms.pop().expect("an `if` has one arm");
            let span = self.close(s);
            let end = els.end;
            let e = self.mk(ExprKind::If(Box::new(cond), then, els), span);
            if arms.is_empty() {
                return Ok(e);
            }
            els = Block {
                stmts: Vec::new(),
                tail: Some(Box::new(e)),
                span,
                end,
                id: self.block_id(),
            };
        }
    }

    fn match_rest(&mut self) -> PResult<ExprKind> {
        let (mode, scrutinee) = if self.eat_sym(Sym::Amp) {
            let m = self.mutability();
            let s = self.nested(Self::unary)?;
            (MatchMode::Borrow(m), s)
        } else {
            (MatchMode::Value, self.nested(Self::cmp)?)
        };
        if let (MatchMode::Borrow(mutability), Tok::Sym(Sym::LBracket)) = (mode, self.peek_at(1))
            && self.is_sym(Sym::LBrace)
        {
            return self.variant_match_rest(mutability, scrutinee);
        }
        let arms = self.comma_list(Sym::LBrace, Sym::RBrace, |p| {
            let astart = p.span();
            let mut pats = Vec::new();
            loop {
                let vstart = p.span();
                let variant = p.ident()?;
                let variant_span = p.close(vstart);
                let has_parens = p.is_sym(Sym::LParen);
                let binders = p.opt_list(Sym::LParen, Sym::RParen, |p| {
                    let bstart = p.span();
                    let b = p.ident()?;
                    Ok((b, p.close(bstart)))
                })?;
                pats.push(VariantPat {
                    variant,
                    variant_span,
                    binders,
                    has_parens,
                });
                if !p.eat_sym(Sym::Pipe) {
                    break;
                }
            }
            if pats.len() > 1
                && let Some((_, at)) =
                    (pats.iter().flat_map(|v| &v.binders)).find(|(b, _)| b != "_")
            {
                return fail(*at, "an arm with several variants binds nothing: write `_`");
            }
            p.expect_sym(Sym::FatArrow)?;
            let body = p.assign_expr()?;
            Ok(MatchArm {
                pats,
                body,
                span: p.close(astart),
            })
        })?;
        Ok(ExprKind::Match {
            mode,
            scrutinee: Box::new(scrutinee),
            arms,
        })
    }

    /// `{ [v](p) => e₁, _ => e₂ }` after `match &x` (W-FieldLoop clause 6).
    fn variant_match_rest(&mut self, mutability: Mutability, scrutinee: Expr) -> PResult<ExprKind> {
        self.expect_sym(Sym::LBrace)?;
        self.expect_sym(Sym::LBracket)?;
        let vstart = self.span();
        let variant = self.named(NameRole::Ref)?;
        let variant_span = self.close(vstart);
        self.expect_sym(Sym::RBracket)?;
        let binder = if self.eat_sym(Sym::LParen) {
            let bstart = self.span();
            let b = self.named(NameRole::Decl)?;
            let span = self.close(bstart);
            self.expect_sym(Sym::RParen)?;
            Some((b, span))
        } else {
            None
        };
        self.expect_sym(Sym::FatArrow)?;
        let then = self.assign_expr()?;
        self.expect_sym(Sym::Comma)?;
        if self.word() != "_" {
            return self.expected("`_` (a reflected `match` ends with a wildcard arm)");
        }
        self.bump();
        self.expect_sym(Sym::FatArrow)?;
        let otherwise = self.assign_expr()?;
        self.eat_sym(Sym::Comma);
        self.expect_sym(Sym::RBrace)?;
        Ok(ExprKind::VariantMatch {
            mutability,
            scrutinee: Box::new(scrutinee),
            variant,
            variant_span,
            binder,
            then: Box::new(then),
            otherwise: Box::new(otherwise),
        })
    }

    /// `comptime match &x { [v](p) => e }` after `comptime` (W-FieldLoop clause 6).
    fn reflect_match_rest(&mut self) -> PResult<ExprKind> {
        self.expect_kw("match")?;
        self.expect_sym(Sym::Amp)?;
        let mutability = self.mutability();
        let scrutinee = self.nested(Self::unary)?;
        self.expect_sym(Sym::LBrace)?;
        self.expect_sym(Sym::LBracket)?;
        let vstart = self.span();
        let variant = self.named(NameRole::Bind)?;
        let variant_span = self.close(vstart);
        self.expect_sym(Sym::RBracket)?;
        let binder = if self.eat_sym(Sym::LParen) {
            let bstart = self.span();
            let b = self.named(NameRole::Decl)?;
            let span = self.close(bstart);
            self.expect_sym(Sym::RParen)?;
            Some((b, span))
        } else {
            None
        };
        self.expect_sym(Sym::FatArrow)?;
        self.comptime.push((variant.clone(), false));
        let arm = self.assign_expr();
        self.comptime.pop();
        let arm = arm?;
        self.eat_sym(Sym::Comma);
        self.expect_sym(Sym::RBrace)?;
        Ok(ExprKind::ReflectMatch {
            mutability,
            scrutinee: Box::new(scrutinee),
            variant,
            variant_span,
            binder,
            arm: Box::new(arm),
        })
    }

    /// `{ [f]: e }` after a reflected literal's `T` or `[v]`, or `{}` after `[v]` (W-FieldLoop
    /// clause 5).
    fn reflect_lit_rest(&mut self, domain: LoopDomain) -> PResult<ExprKind> {
        self.expect_sym(Sym::LBrace)?;
        if self.eat_sym(Sym::RBrace) {
            return Ok(ExprKind::ReflectLit {
                domain,
                clause: None,
            });
        }
        self.expect_sym(Sym::LBracket)?;
        let fstart = self.span();
        let field = self.named(NameRole::Bind)?;
        let field_span = self.close(fstart);
        self.expect_sym(Sym::RBracket)?;
        self.expect_sym(Sym::Colon)?;
        let vstart = self.span();
        self.comptime.push((field.clone(), true));
        let e = self.expr();
        self.comptime.pop();
        let e = e?;
        let span = self.close(vstart);
        self.eat_sym(Sym::Comma);
        let end = self.span();
        self.expect_sym(Sym::RBrace)?;
        let value = Block {
            stmts: Vec::new(),
            tail: Some(Box::new(e)),
            span,
            end,
            id: self.block_id(),
        };
        Ok(ExprKind::ReflectLit {
            domain,
            clause: Some(FieldClause {
                field,
                field_span,
                value,
            }),
        })
    }

    /// `for x in variants<T>() | fields<T>() | v.fields() { … }` after `comptime`.
    fn field_loop_rest(&mut self) -> PResult<ExprKind> {
        self.expect_kw("for")?;
        let vstart = self.span();
        let var = self.named(NameRole::Bind)?;
        let var_span = self.close(vstart);
        self.expect_kw("in")?;
        let dstart = self.span();
        let raw = self.is_raw();
        let word = self.ident()?;
        let domain = match word.as_str() {
            "variants" | "fields" if !raw && self.is_sym(Sym::Lt) => {
                self.expect_sym(Sym::Lt)?;
                let t = self.ty()?;
                self.expect_sym(Sym::Gt)?;
                self.expect_sym(Sym::LParen)?;
                self.expect_sym(Sym::RParen)?;
                let span = self.close(dstart);
                if word == "variants" {
                    LoopDomain::Variants(t, span)
                } else {
                    LoopDomain::Fields(t, span)
                }
            }
            _ => {
                self.expect_sym(Sym::Dot)?;
                self.expect_kw("fields")?;
                self.expect_sym(Sym::LParen)?;
                self.expect_sym(Sym::RParen)?;
                LoopDomain::VariantFields(word, self.close(dstart))
            }
        };
        let field = !matches!(domain, LoopDomain::Variants(..));
        self.comptime.push((var.clone(), field));
        let body = self.block();
        self.comptime.pop();
        Ok(ExprKind::FieldLoop {
            var,
            var_span,
            domain,
            body: body?,
        })
    }

    /// `['l] x in lo..hi { … }` (or `..=`) after `for`: a counted loop.
    fn for_rest(&mut self) -> PResult<ExprKind> {
        let label = self.opt_label();
        let vstart = self.span();
        let var = self.named(NameRole::Bind)?;
        let var_span = self.close(vstart);
        self.expect_kw("in")?;
        let lo = self.nested(Self::cmp)?;
        self.expect_sym(Sym::Dot)?;
        self.expect_sym(Sym::Dot)?;
        let inclusive = self.eat_sym(Sym::Assign);
        let hi = self.nested(Self::cmp)?;
        Ok(ExprKind::For {
            label,
            var,
            var_span,
            lo: Box::new(lo),
            hi: Box::new(hi),
            inclusive,
            body: self.block()?,
        })
    }

    fn opt_label(&mut self) -> Option<String> {
        if !matches!(self.peek(), Tok::Label(_)) {
            return None;
        }
        let Tok::Label(l) = self.take() else {
            unreachable!("peeked a label")
        };
        Some(l)
    }

    /// The operand of `return` or `break`, when one follows.
    fn exit_operand(&mut self) -> PResult<Option<Box<Expr>>> {
        let none = matches!(
            self.peek(),
            Tok::Sym(Sym::Semi | Sym::RBrace | Sym::Comma | Sym::RParen | Sym::RBracket) | Tok::Eof
        ) || self.is_kw("on_abort");
        (!none).then(|| self.expr().map(Box::new)).transpose()
    }

    /// One entry of a `move(…)` list: `x`, or `x on_abort { … }` / `x on_abort y` (R-Held).
    fn moved(&mut self) -> PResult<Moved> {
        let start = self.span();
        let name = self.named(NameRole::Ref)?;
        let span = self.close(start);
        let guard = if self.eat_kw("on_abort") {
            Some(if self.is_sym(Sym::LBrace) {
                Guard::Block(self.block()?)
            } else {
                let at = self.span();
                let name = self.ident()?;
                Guard::Canonical(name, self.close(at))
            })
        } else {
            None
        };
        Ok(Moved { name, span, guard })
    }

    /// `|params| -> T { … }` of a closure binding regions `rparams` and capabilities `caps`.
    fn closure_rest(&mut self, rparams: Vec<String>, caps: Vec<CapParam>) -> PResult<ExprKind> {
        let params = self.comma_list(Sym::Pipe, Sym::Pipe, Self::param)?;
        self.expect_sym(Sym::Arrow)?;
        let ret = self.ty()?;
        let body = self.block()?;
        Ok(ExprKind::Closure {
            rparams,
            caps,
            params,
            ret,
            body,
            moves: Vec::new(),
        })
    }
}
