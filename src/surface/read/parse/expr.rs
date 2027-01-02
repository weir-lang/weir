//! The expression grammar: blocks and statements, operators by precedence, postfix and
//! primary forms, patterns, and the constructs with a body (`if`, `match`, loops, `with`,
//! closures). It calls the cursor and the type grammar.

use super::*;

/// The error at a `let` that is no operand of a condition's `&&`, or at what stands beside one.
const LET_OPERAND: &str = "a `let` stands in the condition of an `if` or a `while`, joined with `&&` alone, as its names are bound only where every test holds";

impl<'s> Parser<'s> {
    pub(super) fn block(&mut self) -> PResult<()> {
        let depth = self.depth;
        let r = self.nested(|p| p.sub(SyntaxKind::Block, Self::block_body));
        self.depth = depth;
        r
    }

    /// `{ stmt… [tail] }`. No declaration but a `const` starts inside a block: one there means
    /// the block's `}` was left out, reported once, and the declaration is parsed as such.
    fn block_body(&mut self) -> PResult<()> {
        self.expect_sym(Sym::LBrace)?;
        while !self.eat_sym(Sym::RBrace) {
            if self.is_eof() || (self.at_decl_start() && !self.is_kw("const")) {
                return self.expected("`}`");
            }
            // Recover the block once, not every remaining statement, at the nesting limit.
            if self.depth == MAX_NESTING {
                return self.err_here(format!("nesting too deep: more than {MAX_NESTING} levels"));
            }
            self.block_member();
            // A flat sequence of installs builds a nested expression, just like braced ones.
            if matches!(self.children.last(), Some(Child::Node(n)) if n.kind == SyntaxKind::StmtWith)
            {
                self.descend()?;
            }
        }
        Ok(())
    }

    /// A statement, or the block's tail: an expression followed by `}`.
    fn block_member(&mut self) {
        if self.is_kw("let") {
            return self.member(Self::recover_block_stmt, |p| {
                p.let_stmt()?;
                Ok(SyntaxKind::StmtLet)
            });
        }
        if self.is_kw("const") {
            return self.member(Self::recover_block_stmt, |p| {
                p.bump_kw();
                p.const_decl()?;
                Ok(SyntaxKind::Const)
            });
        }
        let before = self.pos;
        let depth = self.brace_depth;
        let m = self.begin();
        let parsed = if self.is_kw("with") {
            match self.nested(Self::with_head) {
                Ok(()) if self.eat_sym(Sym::Semi) => {
                    self.end(m, SyntaxKind::StmtWith);
                    return;
                }
                Ok(()) => self.nested(|p| {
                    p.body_block()?;
                    p.end(m, SyntaxKind::ExprWith);
                    p.postfix_tail(m)?;
                    p.on_abort_tail(m)
                }),
                Err(e) => Err(e),
            }
        } else if self.starts_blocklike() {
            self.blocklike_stmt_expr()
        } else {
            self.expr_or_assign()
        };
        if parsed.is_ok() && self.is_sym(Sym::RBrace) {
            return;
        }
        let ended = parsed.and_then(|()| {
            let blocklike = self.children[m.at..]
                .last()
                .is_some_and(|c| matches!(c, Child::Node(n) if Self::is_blocklike_kind(n.kind)));
            if self.eat_sym(Sym::Semi) || blocklike {
                Ok(())
            } else {
                self.expected("`;` or `}`")
            }
        });
        match ended {
            Ok(()) => self.end(m, SyntaxKind::StmtExpr),
            Err(e) => {
                self.record(e);
                let closed = self.close_braces(depth);
                self.recover_block_stmt(closed || self.pos > before);
                self.end(m, SyntaxKind::Error);
            }
        }
    }

    /// `recover_stmt` for a statement of a block: after the `}` it stopped at, an `else` goes
    /// on with the failed `if` and a `;` ends the failed `let … else`, so neither is parsed as
    /// a statement of its own.
    fn recover_block_stmt(&mut self, consumed_any: bool) {
        self.recover_stmt(consumed_any);
        while self.after_rbrace() && self.is_kw("else") {
            self.bump();
            self.recover_stmt(true);
        }
        if self.after_rbrace() {
            self.eat_sym(Sym::Semi);
        }
    }

    /// Whether the last token consumed into the current node is a `}`.
    fn after_rbrace(&self) -> bool {
        let rbrace = TokenKind::Sym(Sym::RBrace);
        matches!(self.children.last(), Some(Child::Token(t)) if t.kind == rbrace)
    }

    fn is_blocklike_kind(k: SyntaxKind) -> bool {
        matches!(
            k,
            SyntaxKind::ExprIf
                | SyntaxKind::ExprMatch
                | SyntaxKind::ExprLoop
                | SyntaxKind::ExprWhile
                | SyntaxKind::ExprFor
                | SyntaxKind::ExprFieldLoop
                | SyntaxKind::ExprReflectMatch
                | SyntaxKind::ExprWith
                | SyntaxKind::ExprBlock
                | SyntaxKind::ExprShield
                | SyntaxKind::ExprWithin
                | SyntaxKind::ExprUnsafe
                | SyntaxKind::ExprWrapping
                | SyntaxKind::ExprPar
        )
    }

    fn let_stmt(&mut self) -> PResult<()> {
        self.expect_kw("let")?;
        self.stray_mut("locals");
        // `let x …` binds a name; anything else is an irrefutable pattern (`let (a, b) = t;`).
        if self.binds_name(&[Sym::Colon, Sym::Assign, Sym::Semi]) {
            self.value_name("local")?;
        } else {
            self.pattern()?;
        }
        let typed = self.eat_sym(Sym::Colon);
        if typed {
            self.ty()?;
        }
        // `let x: T;` declares an uninitialised local (R-Init); the initialiser is `uninit`.
        if typed && self.eat_sym(Sym::Semi) {
            return Ok(());
        }
        self.expect_sym(Sym::Assign)?;
        self.expr()?;
        // `let p = e else { … };`: the block runs when `p` does not match, and leaves. A name
        // before it is then the pattern it is in a `match` arm.
        if self.eat_kw("else") {
            self.body_block()?;
        }
        self.expect_sym(Sym::Semi)
    }

    fn expr_or_assign(&mut self) -> PResult<()> {
        let m = self.begin();
        self.expr()?;
        let n = self.assign_op_len();
        if n > 0 {
            for _ in 0..n {
                self.bump();
            }
            let r = self.expr();
            self.end(m, SyntaxKind::ExprAssign);
            return r;
        }
        Ok(())
    }

    /// The token count of the assignment operator at the cursor, or 0 when none starts there:
    /// `<<=` and `>>=` are two adjacent tokens, `<` and `<=` or `>` and `>=`, as a shift is two
    /// `<` or `>` (`shift_op`).
    fn assign_op_len(&self) -> usize {
        let t = self.peek();
        match t.kind {
            TokenKind::Sym(
                Sym::Assign
                | Sym::PlusEq
                | Sym::MinusEq
                | Sym::StarEq
                | Sym::SlashEq
                | Sym::PercentEq
                | Sym::WrapAddEq
                | Sym::WrapSubEq
                | Sym::WrapMulEq
                | Sym::SatAddEq
                | Sym::SatSubEq
                | Sym::SatMulEq
                | Sym::AmpEq
                | Sym::PipeEq
                | Sym::CaretEq,
            ) => 1,
            TokenKind::Sym(s @ (Sym::Lt | Sym::Gt)) => {
                let next = self.peek_at(1);
                let eq = if s == Sym::Lt { Sym::Le } else { Sym::Ge };
                usize::from(t.hi == next.lo && next.kind == TokenKind::Sym(eq)) * 2
            }
            _ => 0,
        }
    }

    fn expr_no_struct(&mut self) -> PResult<()> {
        self.with_struct_lit(false, Self::expr)
    }

    pub(super) fn expr_inner(&mut self) -> PResult<()> {
        self.on_abort_chain(Self::range_expr)
    }

    /// `a..b` or `a..=b`, a range value (surface.md §5): below `??`, not chained.
    fn range_expr(&mut self) -> PResult<()> {
        let m = self.begin();
        self.coalesce_expr()?;
        if !self.allow_range
            || self.saw_let
            || !(self.is_sym(Sym::DotDot) || self.is_sym(Sym::DotDotEq))
        {
            return Ok(());
        }
        self.bump();
        self.in_cond = false;
        let r = self.nested(Self::coalesce_expr);
        self.end(m, SyntaxKind::ExprRange);
        r
    }

    /// `a ?? b` (surface.md §5): below `||`, right-associative, so `a ?? b ?? c` is
    /// `a ?? (b ?? c)`.
    fn coalesce_expr(&mut self) -> PResult<()> {
        let m = self.begin();
        self.or_expr()?;
        if self.saw_let || !self.is_sym(Sym::QuestionQuestion) {
            return Ok(());
        }
        self.bump();
        self.in_cond = false;
        if let TokenKind::Sym(Sym::RParen | Sym::RBrace | Sym::RBracket | Sym::Semi | Sym::Comma) =
            self.peek().kind
        {
            return self.expected(
                "the value for `None` after `??`, which is one operator (`?` twice is `(e?)?`)",
            );
        }
        let r = self.nested(Self::coalesce_expr);
        self.end(m, SyntaxKind::ExprCoalesce);
        r
    }

    /// A block-like expression starting a statement ends it (as in Rust): only postfix forms
    /// and `on_abort` continue it, so `{ … } *p` is two statements.
    fn blocklike_stmt_expr(&mut self) -> PResult<()> {
        self.nested(|p| p.on_abort_chain(Self::postfix_expr))
    }

    fn starts_blocklike(&self) -> bool {
        match &self.peek().kind {
            TokenKind::Sym(Sym::LBrace) | TokenKind::Label => true,
            TokenKind::Ident => match self.word() {
                "if" | "match" | "loop" | "while" | "with" | "shield" | "unsafe" | "wrapping"
                | "par" => true,
                "within" => self.peek_at(1).kind == TokenKind::Ident,
                "for" => !self.is_sym_at(1, Sym::Lt),
                "comptime" => matches!(self.word_at(1), "for" | "match"),
                _ => false,
            },
            _ => false,
        }
    }

    fn on_abort_chain(&mut self, operand: fn(&mut Self) -> PResult<()>) -> PResult<()> {
        let m = self.begin();
        operand(self)?;
        self.on_abort_tail(m)
    }

    fn on_abort_tail(&mut self, m: Mark) -> PResult<()> {
        let depth = self.depth;
        let r = (|| {
            while self.is_kw("on_abort") {
                self.descend()?;
                self.bump_kw();
                self.sub(SyntaxKind::Guard, |p| {
                    if p.is_sym(Sym::LBrace) {
                        p.block()
                    } else {
                        p.name()
                    }
                })?;
                self.end(m, SyntaxKind::ExprOnAbort);
            }
            Ok(())
        })();
        self.depth = depth;
        r
    }

    fn or_expr(&mut self) -> PResult<()> {
        let m = self.begin();
        self.and_expr()?;
        // `let` goes with `&&` alone.
        if self.saw_let || self.in_let || !self.is_sym(Sym::OrOr) {
            return Ok(());
        }
        self.in_cond = false;
        self.bin_rest(m, Self::and_expr, |p| usize::from(p.is_sym(Sym::OrOr)))
    }

    fn and_expr(&mut self) -> PResult<()> {
        self.bin_level(Self::and_operand, |p| {
            usize::from(p.is_sym(Sym::AndAnd) && !p.in_let)
        })
    }

    /// An operand of `&&`: in a condition, `let pattern = scrutinee` too.
    fn and_operand(&mut self) -> PResult<()> {
        if !(self.in_cond && self.is_kw("let")) {
            // What the operand holds (a `return`'s value, a closure's body) is none of the chain.
            let in_cond = std::mem::take(&mut self.in_cond);
            let r = self.cmp_expr();
            self.in_cond = in_cond;
            return r;
        }
        self.sub(SyntaxKind::LetCond, |p| {
            p.bump_kw();
            p.pattern()?;
            p.expect_sym(Sym::Assign)?;
            if p.eat_sym(Sym::Amp) {
                p.eat_kw("mut");
                return p.with_struct_lit(false, |p| p.nested(Self::unary_expr));
            }
            p.with_struct_lit(false, |p| {
                p.in_let = true;
                p.expr()
            })
        })?;
        self.saw_let = true;
        Ok(())
    }

    /// `a < b`; a chain `lo <= i < hi` of one direction, left-nested `ExprBinary`s the build
    /// reads as one chain; a membership `x in lo..hi` (`ExprIn`); or a pattern test `e is p`
    /// (`ExprIs`). None chains with another (surface.md §5).
    fn cmp_expr(&mut self) -> PResult<()> {
        let m = self.begin();
        self.bit_or_expr()?;
        if self.is_kw("in") {
            self.bump_kw();
            let r = self.nested(|p| {
                p.bit_or_expr()?;
                if !p.eat_sym(Sym::DotDot) && !p.eat_sym(Sym::DotDotEq) {
                    return p.expected("`..` or `..=`: `in` tests a range `lo..hi` or `lo..=hi`");
                }
                p.bit_or_expr()
            });
            self.end(m, SyntaxKind::ExprIn);
            r?;
            if self.cmp_op().is_some() || self.is_kw("in") || self.is_kw("is") {
                return self.err_here("`x in lo..hi` does not chain: join it with `&&`");
            }
            return Ok(());
        }
        // No identifier follows an operand but a word that goes on with it, so `is` is this one
        // here and a name wherever a name may stand.
        if self.is_kw("is") {
            self.bump_kw();
            let bare = std::mem::replace(&mut self.bare_pattern, !self.allow_struct_lit);
            let r = self.pattern();
            self.bare_pattern = bare;
            self.end(m, SyntaxKind::ExprIs);
            r?;
            if self.cmp_op().is_some() || self.is_kw("in") || self.is_kw("is") {
                return self.err_here(
                    "`e is p` does not chain: join it with `&&`, or parenthesise it to compare its `Bool`",
                );
            }
            return Ok(());
        }
        let Some(first) = self.cmp_op() else {
            return Ok(());
        };
        let depth = self.depth;
        let r = (|| {
            let mut chained = false;
            while let Some(op) = self.cmp_op() {
                if chained {
                    self.chain_step(first, op);
                }
                chained = true;
                self.descend()?;
                self.bump();
                let r = self.bit_or_expr();
                self.end(m, SyntaxKind::ExprBinary);
                r?;
            }
            if self.is_kw("in") {
                return self.err_here("`in` does not chain with a comparison: join them with `&&`");
            }
            if self.is_kw("is") {
                return self.err_here("`is` does not chain with a comparison: join them with `&&`");
            }
            Ok(())
        })();
        self.depth = depth;
        r
    }

    /// The comparison operator at the cursor, if one starts there (`<<=` and `>>=` do not).
    pub(super) fn cmp_op(&self) -> Option<Sym> {
        match self.peek().kind {
            TokenKind::Sym(s @ (Sym::Lt | Sym::Gt | Sym::Le | Sym::Ge | Sym::EqEq | Sym::Ne))
                if self.assign_op_len() != 2 =>
            {
                Some(s)
            }
            _ => None,
        }
    }

    /// Records the `S-Parse` of comparison `op`, at the cursor, continuing a chain that `first`
    /// started, unless both go one way: `<` and `<=`, or `>` and `>=` (surface.md §5). Parsing
    /// goes on, so the chain's every operand is read.
    pub(super) fn chain_step(&mut self, first: Sym, op: Sym) {
        let msg = match (first, op) {
            (Sym::Lt | Sym::Le, Sym::Lt | Sym::Le) | (Sym::Gt | Sym::Ge, Sym::Gt | Sym::Ge) => {
                return;
            }
            (Sym::EqEq | Sym::Ne, _) | (_, Sym::EqEq | Sym::Ne) => {
                "`==` and `!=` do not chain: join the comparisons with `&&`, or parenthesise one to compare its `Bool`"
            }
            _ => {
                "a comparison chain runs one way, `<` and `<=` or `>` and `>=`: join comparisons of two directions with `&&`"
            }
        };
        let e = SurfaceError::new(SRule::Parse, self.span(), msg);
        self.errors.push(e);
    }

    /// One left-associative binary level: `operand (op operand)*`. `op_len` is the token count of
    /// the operator at the cursor, or 0 when none starts there.
    fn bin_level(
        &mut self,
        operand: fn(&mut Self) -> PResult<()>,
        op_len: fn(&Self) -> usize,
    ) -> PResult<()> {
        let m = self.begin();
        operand(self)?;
        self.bin_rest(m, operand, op_len)
    }

    /// The rest of a `bin_level` whose first operand, from `m` on, is parsed.
    fn bin_rest(
        &mut self,
        m: Mark,
        operand: fn(&mut Self) -> PResult<()>,
        op_len: fn(&Self) -> usize,
    ) -> PResult<()> {
        let depth = self.depth;
        let r = (|| {
            loop {
                let n = op_len(self);
                if n == 0 {
                    return Ok(());
                }
                self.descend()?;
                for _ in 0..n {
                    self.bump();
                }
                let r = operand(self);
                self.end(m, SyntaxKind::ExprBinary);
                r?;
            }
        })();
        self.depth = depth;
        r
    }

    fn bit_or_expr(&mut self) -> PResult<()> {
        self.bin_level(Self::bit_xor_expr, |p| usize::from(p.is_sym(Sym::Pipe)))
    }

    fn bit_xor_expr(&mut self) -> PResult<()> {
        self.bin_level(Self::bit_and_expr, |p| usize::from(p.is_sym(Sym::Caret)))
    }

    fn bit_and_expr(&mut self) -> PResult<()> {
        self.bin_level(Self::shift_expr, |p| usize::from(p.is_sym(Sym::Amp)))
    }

    fn shift_expr(&mut self) -> PResult<()> {
        self.bin_level(Self::add_expr, Self::shift_op)
    }

    pub(super) fn add_expr(&mut self) -> PResult<()> {
        self.bin_level(Self::mul_expr, |p| {
            usize::from(matches!(
                p.peek().kind,
                TokenKind::Sym(
                    Sym::Plus
                        | Sym::Minus
                        | Sym::WrapAdd
                        | Sym::WrapSub
                        | Sym::SatAdd
                        | Sym::SatSub
                )
            ))
        })
    }

    fn mul_expr(&mut self) -> PResult<()> {
        self.bin_level(Self::unary_expr, |p| {
            usize::from(matches!(
                p.peek().kind,
                TokenKind::Sym(Sym::Star | Sym::Slash | Sym::Percent | Sym::WrapMul | Sym::SatMul)
            ))
        })
    }

    /// `<<` or `>>`: two adjacent `<` or `>` tokens. `>>` is never lexed as one token, so
    /// `Vec<Vec<Int>>` still closes its type arguments.
    fn shift_op(&self) -> usize {
        let t = self.peek();
        let next = self.peek_at(1);
        match t.kind {
            TokenKind::Sym(s @ (Sym::Lt | Sym::Gt))
                if t.hi == next.lo && next.kind == TokenKind::Sym(s) =>
            {
                2
            }
            _ => 0,
        }
    }

    fn unary_expr(&mut self) -> PResult<()> {
        if self.is_sym(Sym::Amp) {
            return self.sub(SyntaxKind::ExprBorrow, |p| {
                p.bump();
                p.eat_kw("mut");
                p.nested(Self::unary_expr)
            });
        }
        if matches!(
            self.peek().kind,
            TokenKind::Sym(Sym::Star | Sym::Bang | Sym::Minus)
        ) {
            return self.sub(SyntaxKind::ExprUnary, |p| {
                p.bump();
                p.nested(Self::unary_expr)
            });
        }
        self.postfix_expr()?;
        // A Rust habit: no identifier follows an operand, so `as` here is a cast.
        if self.is_kw("as") {
            return self.err_here(
                "Weir has no `as`: use `T::from(x)`, `T::try_from(x)`, `x.wrap::<T>()` or `x.sat::<T>()`",
            );
        }
        Ok(())
    }

    fn postfix_expr(&mut self) -> PResult<()> {
        let m = self.begin();
        self.primary_expr()?;
        self.postfix_tail(m)
    }

    fn postfix_tail(&mut self, m: Mark) -> PResult<()> {
        let depth = self.depth;
        let r = (|| {
            loop {
                let member = self.is_sym(Sym::Dot) && self.peek_at(1).kind == TokenKind::Ident;
                // `t.0`, and `t.0.1`, which lexes as one float `0.1`: tuple fields.
                let numbered = self.is_sym(Sym::Dot)
                    && matches!(
                        self.peek_at(1).kind,
                        TokenKind::Int(_, None) | TokenKind::Float(None)
                    );
                let reflected = self.is_sym(Sym::Dot) && self.is_sym_at(1, Sym::LBracket);
                let index = self.is_sym(Sym::LBracket);
                // `(e.f)(x)`: a call of what a parenthesized expression holds (a `dyn` box).
                let call = self.is_sym(Sym::LParen)
                    && matches!(self.children.last(), Some(Child::Node(n)) if n.kind == SyntaxKind::ExprParen);
                if !member
                    && !numbered
                    && !reflected
                    && !index
                    && !call
                    && !self.is_sym(Sym::Question)
                {
                    return Ok(());
                }
                self.descend()?;
                let (kind, r) = if reflected {
                    self.bump();
                    self.bump();
                    let r = self.name().and_then(|()| self.expect_sym(Sym::RBracket));
                    (SyntaxKind::ExprReflectField, r)
                } else if member {
                    self.bump();
                    let field = self.peek();
                    let (name, at) = (field.text(self.src), field.span(self.file));
                    self.bump();
                    if self.eat_sym(Sym::ColonColon) {
                        let r = self.targs_required().and_then(|()| self.args_node());
                        (SyntaxKind::ExprMethodCall, r)
                    } else if self.is_sym(Sym::LParen) {
                        (SyntaxKind::ExprMethodCall, self.args_node())
                    } else {
                        // `v._0`: a tuple struct's field is read by position, `v.0`.
                        if let Some(n) = tuple_field_index(name) {
                            let msg = format!(
                                "`{name}` names a tuple struct's field, which is read by position: write `.{n}`"
                            );
                            self.errors.push(SurfaceError::new(SRule::Parse, at, msg));
                        }
                        (SyntaxKind::ExprField, Ok(()))
                    }
                } else if numbered {
                    self.bump();
                    let digits = self.peek().text(self.src);
                    let r = if digits.bytes().all(|b| b.is_ascii_digit() || b == b'.') {
                        Ok(())
                    } else {
                        self.expected("a tuple field (`t.0`, `t.0.1`)")
                    };
                    self.bump();
                    (SyntaxKind::ExprField, r)
                } else if call {
                    (SyntaxKind::ExprCall, self.args_node())
                } else if self.eat_sym(Sym::Question) {
                    (SyntaxKind::ExprTry, Ok(()))
                } else {
                    (
                        SyntaxKind::ExprIndex,
                        self.sub(SyntaxKind::IndexArg, Self::index_arg),
                    )
                };
                self.end(m, kind);
                r?;
            }
        })();
        self.depth = depth;
        r
    }

    fn args_node(&mut self) -> PResult<()> {
        self.sub(SyntaxKind::Args, |p| {
            p.with_struct_lit(true, |p| {
                p.with_range(true, |p| {
                    p.comma_list(Sym::LParen, Sym::RParen, Self::call_arg)
                })
            })
        })
    }

    /// A call argument: `&out e` passes `e` as `&mut e` to an `out` parameter (R-Init).
    fn call_arg(&mut self) -> PResult<()> {
        if self.is_sym(Sym::Amp) && self.word_at(1) == "out" && !self.word_at(2).is_empty() {
            return self.sub(SyntaxKind::ExprBorrow, |p| {
                p.bump();
                p.bump_kw();
                p.nested(Self::unary_expr)
            });
        }
        self.expr()
    }

    /// `[lo..hi]`, `[i]`, `[..]`, `[lo..]`, `[..hi]` after a postfix base.
    fn index_arg(&mut self) -> PResult<()> {
        self.expect_sym(Sym::LBracket)?;
        self.with_struct_lit(true, |p| {
            p.with_range(false, |p| {
                if !p.is_sym(Sym::DotDot) && !p.is_sym(Sym::DotDotEq) {
                    p.expr()?;
                }
                if p.is_sym(Sym::DotDotEq) {
                    return p.expected(
                        "`]` or `..`: the range of a view ends before its bound, `..end + 1` for the elements through `end`",
                    );
                }
                if p.eat_sym(Sym::DotDot) && !p.is_sym(Sym::RBracket) {
                    p.expr()?;
                }
                Ok(())
            })
        })?;
        self.expect_sym(Sym::RBracket)
    }

    /// `ident[` is a call's capability list only when the matching `]` is followed by `(`.
    fn bracket_is_caps(&self) -> bool {
        let mut depth = 0i32;
        let mut k = 0;
        while self.pos + k < self.non_trivia.len() {
            match self.peek_at(k).kind {
                TokenKind::Sym(Sym::LBracket) => depth += 1,
                TokenKind::Sym(Sym::RBracket) => {
                    depth -= 1;
                    if depth == 0 {
                        return self.is_sym_at(k + 1, Sym::LParen);
                    }
                }
                _ => {}
            }
            k += 1;
        }
        false
    }

    fn cap_args_node(&mut self) -> PResult<()> {
        self.sub(SyntaxKind::CapArgs, |p| {
            p.comma_list(Sym::LBracket, Sym::RBracket, Self::cap_arg)
        })
    }

    fn cap_arg(&mut self) -> PResult<()> {
        self.sub(SyntaxKind::CapArg, |p| {
            p.ident()?;
            if p.eat_sym(Sym::Dot) {
                match p.word() {
                    "alloc" | "free" => {
                        p.bump_kw();
                    }
                    _ => return p.expected("`alloc` or `free` (what a region supplies)"),
                }
            }
            Ok(())
        })
    }

    /// `{ f: e, g, …, ..base }`: a field without `: e` is shorthand for `g: g`, and `..base`,
    /// last, gives every field not named (surface.md §5).
    fn field_inits(&mut self) -> PResult<()> {
        self.with_struct_lit(true, |p| {
            p.with_range(true, |p| {
                p.comma_list(Sym::LBrace, Sym::RBrace, |p| {
                    if p.is_sym(Sym::DotDot) {
                        return p.struct_base();
                    }
                    p.sub(SyntaxKind::FieldInit, |p| {
                        p.field_ident("a struct literal")?;
                        if p.eat_sym(Sym::Colon) {
                            p.expr()?;
                        } else if !p.is_sym(Sym::Comma) && !p.is_sym(Sym::RBrace) {
                            return p.expected("`:`, `,` or `}`");
                        }
                        Ok(())
                    })
                })
            })
        })
    }

    /// `..e` of a literal's braces, which end after it.
    fn struct_base(&mut self) -> PResult<()> {
        self.sub(SyntaxKind::StructBase, |p| {
            p.bump();
            if p.is_sym(Sym::RBrace) {
                return p.expected(
                    "the value that gives the other fields, `..base` (a bare `..` is a pattern's)",
                );
            }
            p.expr()
        })?;
        if self.is_sym(Sym::Comma) {
            let last = self.is_sym_at(1, Sym::RBrace);
            let msg = match last {
                true => "`..base` ends the literal: no comma follows it",
                false => "`..base` ends the literal: write the fields given before it",
            };
            if !last {
                return self.err_here(msg);
            }
            let comma = self.span();
            self.old_form(
                comma,
                msg,
                ("drop the comma", true),
                vec![(comma, String::new())],
            );
        }
        Ok(())
    }

    fn primary_expr(&mut self) -> PResult<()> {
        // No identifier follows a name but a word that goes on with it.
        if self.is_kw("let")
            && self.peek_at(1).kind == TokenKind::Ident
            && !matches!(self.word_at(1), "is" | "in" | "as" | "on_abort")
        {
            return self.err_here(LET_OPERAND);
        }
        match &self.peek().kind {
            TokenKind::Int(..)
            | TokenKind::Char(_)
            | TokenKind::Float(_)
            | TokenKind::Str
            | TokenKind::ByteStr => self.sub(SyntaxKind::ExprLit, |p| {
                p.bump();
                Ok(())
            }),
            TokenKind::Interp(Piece::Whole) => self.sub(SyntaxKind::ExprInterp, |p| {
                p.bump();
                Ok(())
            }),
            // `f"…{e}…{e:spec}…"`: each hole one expression, struct literals allowed as in `( )`,
            // and its format specification, which the lexer made one token.
            TokenKind::Interp(Piece::Open) => self.sub(SyntaxKind::ExprInterp, |p| {
                p.bump();
                loop {
                    p.with_struct_lit(true, Self::expr)?;
                    if p.peek().kind == TokenKind::FmtSpec {
                        p.bump();
                    }
                    match p.peek().kind {
                        TokenKind::Interp(Piece::Mid) => {
                            p.bump();
                        }
                        TokenKind::Interp(Piece::Close) => {
                            p.bump();
                            return Ok(());
                        }
                        // A `:` the lexer made no spec: what follows it is not one (§2).
                        _ if p.is_sym(Sym::Colon) => {
                            return p.expected(
                                "`}` closing the interpolated expression, or a `:` and a format \
                                 specification running to it, Rust's \
                                 `[[fill]align][sign]['#']['0'][width]['.'precision]type`",
                            );
                        }
                        _ => return p.expected("`}` closing the interpolated expression"),
                    }
                }
            }),
            TokenKind::Hole => self.sub(SyntaxKind::ExprHole, |p| {
                p.bump();
                Ok(())
            }),
            TokenKind::Sym(Sym::LParen) if self.is_sym_at(1, Sym::RParen) => {
                self.sub(SyntaxKind::ExprUnit, |p| {
                    p.bump();
                    p.bump();
                    Ok(())
                })
            }
            // `(e)`, or a tuple `(a, b, …)`.
            TokenKind::Sym(Sym::LParen) => {
                let m = self.begin();
                self.bump();
                let r = self.with_struct_lit(true, |p| {
                    p.with_range(true, Self::expr)?;
                    if !p.is_sym(Sym::Comma) {
                        return Ok(SyntaxKind::ExprParen);
                    }
                    while p.eat_sym(Sym::Comma) && !p.is_sym(Sym::RParen) {
                        p.with_range(true, Self::expr)?;
                    }
                    Ok(SyntaxKind::ExprTuple)
                });
                let (kind, r) = match r {
                    Ok(k) => (k, self.expect_sym(Sym::RParen)),
                    Err(e) => (SyntaxKind::ExprParen, Err(e)),
                };
                self.end(m, kind);
                r
            }
            TokenKind::Sym(Sym::LBrace) => self.block_expr(),
            // `[v] { [f]: e }` or `[v] {}`: no other expression opens `[` name `]` `{` where a
            // struct literal may stand (in a condition the `{` opens the block).
            TokenKind::Sym(Sym::LBracket)
                if self.allow_struct_lit
                    && self.peek_at(1).kind == TokenKind::Ident
                    && self.is_sym_at(2, Sym::RBracket)
                    && self.is_sym_at(3, Sym::LBrace) =>
            {
                self.sub(SyntaxKind::ExprReflectLit, |p| {
                    p.bump();
                    p.ident()?;
                    p.expect_sym(Sym::RBracket)?;
                    p.reflect_lit_body()
                })
            }
            // There `[v] {} {` or `[v] { [f]:` can only be a reflected literal before the body,
            // which needs parentheses, as a struct literal does.
            TokenKind::Sym(Sym::LBracket)
                if self.peek_at(1).kind == TokenKind::Ident
                    && self.is_sym_at(2, Sym::RBracket)
                    && self.is_sym_at(3, Sym::LBrace)
                    && (self.is_sym_at(4, Sym::RBrace) && self.is_sym_at(5, Sym::LBrace)
                        || self.is_sym_at(4, Sym::LBracket)
                            && self.peek_at(5).kind == TokenKind::Ident
                            && self.is_sym_at(6, Sym::RBracket)
                            && self.is_sym_at(7, Sym::Colon)) =>
            {
                self.err_here(
                    "a reflected literal in a `for` head, a condition or a `match` scrutinee is parenthesised, `([v] {})`: there `{` opens the body",
                )
            }
            // `[x; n]` (a repeat) or `[a, b, …]` (a list): the token after the first element
            // decides.
            TokenKind::Sym(Sym::LBracket) => {
                let m = self.begin();
                self.bump();
                let mut kind = SyntaxKind::ExprArrayList;
                let r = self.with_struct_lit(true, |p| {
                    if p.is_sym(Sym::RBracket) {
                        return p.expect_sym(Sym::RBracket);
                    }
                    p.expr()?;
                    if p.eat_sym(Sym::Semi) {
                        kind = SyntaxKind::ExprArray;
                        p.expr()?;
                        return p.expect_sym(Sym::RBracket);
                    }
                    while p.eat_sym(Sym::Comma) && !p.is_sym(Sym::RBracket) {
                        p.expr()?;
                    }
                    p.expect_sym(Sym::RBracket)
                });
                self.end(m, kind);
                r
            }
            TokenKind::Sym(Sym::Pipe) | TokenKind::Sym(Sym::OrOr) => {
                self.sub(SyntaxKind::ExprClosure, Self::closure_expr)
            }
            TokenKind::Label => {
                let m = self.begin();
                self.bump();
                let (kind, r) = match self.expect_sym(Sym::Colon) {
                    Err(e) => (SyntaxKind::Error, Err(e)),
                    Ok(()) => match self.word() {
                        "loop" => (SyntaxKind::ExprLoop, self.loop_expr()),
                        "while" => (SyntaxKind::ExprWhile, self.while_expr()),
                        "for" => (SyntaxKind::ExprFor, self.for_expr()),
                        _ => (SyntaxKind::Error, self.expected("`loop`, `while` or `for`")),
                    },
                };
                self.end(m, kind);
                r
            }
            // `resume::held(3)`: the first word of a path names a module or a type.
            TokenKind::Ident if self.is_sym_at(1, Sym::ColonColon) => {
                self.name_or_call_or_struct()
            }
            // `new(3)`: a call of a function so named, which only its path reaches.
            TokenKind::Ident
                if matches!(
                    self.word(),
                    "new" | "destroy" | "forget" | "discard" | "cancel" | "resume"
                ) && self.is_sym_at(1, Sym::LParen) =>
            {
                let w = self.word();
                let form = super::expr_form(w).expect("a word that starts an expression");
                self.err_here(format!(
                    "`{w}` starts an expression, `{form}`, so `{w}(…)` calls no function of that name: call a `pub` one by its module's path, `m::{w}(…)`, and an op by its effect, `E.{w}(…)`"
                ))
            }
            TokenKind::Ident => match self.word() {
                "true" | "false" => self.sub(SyntaxKind::ExprLit, |p| {
                    p.bump_kw();
                    Ok(())
                }),
                "if" => self.sub(SyntaxKind::ExprIf, Self::if_expr),
                "match" => self.sub(SyntaxKind::ExprMatch, Self::match_expr),
                "loop" => self.sub(SyntaxKind::ExprLoop, Self::loop_expr),
                "while" => self.sub(SyntaxKind::ExprWhile, Self::while_expr),
                "for" if self.is_sym_at(1, Sym::Lt) => {
                    self.sub(SyntaxKind::ExprClosure, Self::closure_expr)
                }
                "move" if self.is_sym_at(1, Sym::LParen) => {
                    self.sub(SyntaxKind::ExprClosure, Self::closure_expr)
                }
                "dyn"
                    if self.is_sym_at(1, Sym::Pipe)
                        || self.is_sym_at(1, Sym::OrOr)
                        || matches!(self.word_at(1), "mut" | "for") =>
                {
                    self.sub(SyntaxKind::ExprDyn, |p| {
                        p.bump_kw();
                        p.eat_kw("mut");
                        p.sub(SyntaxKind::ExprClosure, Self::closure_expr)
                    })
                }
                "for" => self.sub(SyntaxKind::ExprFor, Self::for_expr),
                "comptime" if self.word_at(1) == "for" => {
                    self.sub(SyntaxKind::ExprFieldLoop, Self::field_loop_expr)
                }
                "comptime" if self.word_at(1) == "match" => {
                    self.sub(SyntaxKind::ExprReflectMatch, Self::reflect_match_expr)
                }
                "with" => self.sub(SyntaxKind::ExprWith, |p| {
                    p.with_head()?;
                    p.body_block()
                }),
                "new" => self.sub(SyntaxKind::ExprNew, |p| {
                    p.bump_kw();
                    if p.eat_sym(Sym::LBracket) {
                        p.cap_arg()?;
                        p.expect_sym(Sym::RBracket)?;
                    }
                    p.generic_path()?;
                    if p.is_sym(Sym::LParen) {
                        p.args_node()
                    } else if p.is_sym(Sym::LBrace) {
                        p.field_inits()
                    } else {
                        Ok(())
                    }
                }),
                "wrapping" => self.sub(SyntaxKind::ExprWrapping, |p| {
                    p.bump_kw();
                    p.body_block()
                }),
                "shield" => self.sub(SyntaxKind::ExprShield, |p| {
                    p.bump_kw();
                    if p.is_sym(Sym::LParen) {
                        return p.err_here(
                            "`shield` starts a block, `shield { … }`: an op of that name is performed on its capability, `c.shield(…)`",
                        );
                    }
                    p.body_block()
                }),
                "within" if self.peek_at(1).kind == TokenKind::Ident => {
                    self.sub(SyntaxKind::ExprWithin, |p| {
                        p.bump_kw();
                        p.bound_expr()?;
                        p.body_block()
                    })
                }
                "unsafe" => self.sub(SyntaxKind::ExprUnsafe, |p| {
                    p.bump_kw();
                    p.body_block()
                }),
                "destroy" => self.sub(SyntaxKind::ExprDestroy, |p| {
                    p.bump_kw();
                    if p.is_sym(Sym::LBracket) {
                        p.cap_args_node()?;
                    }
                    match p.is_sym_at(1, Sym::Dot) {
                        true => p.field_path()?,
                        false => p.name()?,
                    }
                    if p.is_sym(Sym::LBracket) {
                        return p.err_here(
                            "`destroy` ends a local or a field of one, never an element: assign over it, `v[i] = x`, which drops the old one, or take it out of its `Buf`, `v.remove(i)`"
                                .to_string(),
                        );
                    }
                    Ok(())
                }),
                "forget" => self.sub(SyntaxKind::ExprForget, |p| {
                    p.bump_kw();
                    p.name()
                }),
                "discard" => self.sub(SyntaxKind::ExprDiscard, |p| {
                    p.bump_kw();
                    p.name()
                }),
                "resume" => self.sub(SyntaxKind::ExprResume, |p| {
                    p.bump_kw();
                    p.ident()?;
                    p.expect_sym(Sym::LParen)?;
                    p.with_struct_lit(true, Self::expr)?;
                    p.expect_sym(Sym::RParen)
                }),
                "cancel" => self.sub(SyntaxKind::ExprCancel, |p| {
                    p.bump_kw();
                    p.name()
                }),
                "par" if self.is_sym_at(1, Sym::LBracket) => self.sub(SyntaxKind::ExprPar, |p| {
                    let at = p.span();
                    p.bump_kw();
                    let head = (|| {
                        p.expect_sym(Sym::LBracket)?;
                        p.ident()?;
                        p.expect_sym(Sym::RBracket)?;
                        p.ident()
                    })();
                    // `&par[..]`, `par[i] + 1`: a local named `par` reads as this keyword.
                    head.map_err(|mut e| {
                        let note = "`par` starts a `par` expression here (`par[c] i in 0..n { … }`): a local named `par` needs another name";
                        e.notes.push((at, note.to_string()));
                        e
                    })?;
                    p.expect_kw("in")?;
                    if !matches!(p.peek().kind, TokenKind::Int(0, None)) {
                        return p.expected("`0` (a `par` range starts at 0)");
                    }
                    p.bump();
                    p.expect_sym(Sym::DotDot)?;
                    p.expr_no_struct()?;
                    p.body_block()
                }),
                "return" => self.sub(SyntaxKind::ExprReturn, |p| {
                    p.bump_kw();
                    if p.has_exit_operand() {
                        p.expr()?;
                    }
                    Ok(())
                }),
                "break" => self.sub(SyntaxKind::ExprBreak, |p| {
                    p.bump_kw();
                    if p.peek().kind == TokenKind::Label {
                        p.bump();
                    }
                    if p.has_exit_operand() {
                        p.expr()?;
                    }
                    Ok(())
                }),
                "continue" => self.sub(SyntaxKind::ExprContinue, |p| {
                    p.bump_kw();
                    if p.peek().kind == TokenKind::Label {
                        p.bump();
                    }
                    Ok(())
                }),
                _ => self.name_or_call_or_struct(),
            },
            _ => self.expected("expression"),
        }
    }

    fn has_exit_operand(&self) -> bool {
        !matches!(
            self.peek().kind,
            TokenKind::Sym(Sym::Semi | Sym::RBrace | Sym::Comma | Sym::RParen | Sym::RBracket)
                | TokenKind::Eof
        ) && !self.is_kw("on_abort")
    }

    fn name_or_call_or_struct(&mut self) -> PResult<()> {
        let m = self.begin();
        let (mut last, _) = self.ident()?;
        let mut path_kind = SyntaxKind::ExprName;
        while self.is_sym(Sym::ColonColon) && self.peek_at(1).kind == TokenKind::Ident {
            self.bump();
            (last, _) = self.ident()?;
            path_kind = SyntaxKind::ExprPath;
        }
        // `Simd::<T, N>::op`, `Mask::<T, N>::op`: a vector type's built-in; its lane type and
        // count sit in the path, before the op (surface.md §10).
        if path_kind == SyntaxKind::ExprName
            && matches!(last, "Simd" | "Mask")
            && self.is_sym(Sym::ColonColon)
            && self.is_sym_at(1, Sym::Lt)
        {
            self.bump();
            let r = (|| {
                self.lane_targs()?;
                self.expect_sym(Sym::ColonColon)?;
                self.ident()
            })();
            match r {
                Ok((op, _)) => last = op,
                Err(e) => {
                    self.end(m, SyntaxKind::ExprPath);
                    return Err(e);
                }
            }
            path_kind = SyntaxKind::ExprPath;
        }
        // A call's callee is the path before `::<…>`; a struct literal's tokens stay flat.
        let (callee_end, callee_hi) = (self.children.len(), self.prev_hi);
        let has_targs = self.eat_sym(Sym::ColonColon);
        if has_targs && let Err(e) = self.targs_required() {
            self.end(m, path_kind);
            return Err(e);
        }
        if has_targs && self.is_sym(Sym::ColonColon) && self.peek_at(1).kind == TokenKind::Ident {
            let e = self.type_turbofish(callee_hi);
            self.end(m, path_kind);
            return Err(e);
        }
        let upper = starts_upper(last);
        if upper && self.allow_struct_lit && self.is_sym(Sym::LBrace) {
            let (r, kind) = if self.is_sym_at(1, Sym::LBracket) {
                (self.reflect_lit_body(), SyntaxKind::ExprReflectLit)
            } else {
                (self.field_inits(), SyntaxKind::ExprStructLit)
            };
            self.end(m, kind);
            return r;
        }
        if (self.is_sym(Sym::LBracket) && self.bracket_is_caps())
            || self.is_sym(Sym::LParen)
            || has_targs
        {
            let path: Vec<Child> = self.children.drain(m.at..callee_end).collect();
            let callee = Node::new(path_kind, path, m.lo, callee_hi);
            self.children.insert(m.at, Child::Node(callee));
            let r = (|| {
                if self.is_sym(Sym::LBracket) {
                    self.cap_args_node()?;
                }
                self.args_node()
            })();
            self.end(m, SyntaxKind::ExprCall);
            return r;
        }
        self.end(m, path_kind);
        Ok(())
    }

    /// `Buf::<Int>::new(…)`, Rust's type arguments on the type (from `at` to the cursor, at the
    /// `::` before the method's name): Weir writes them after the method, `Buf::new::<Int>(…)`.
    fn type_turbofish(&self, at: u32) -> SurfaceError {
        let targs = &self.src[at as usize..self.prev_hi as usize];
        let method = self.peek_at(1).text(self.src);
        // A message is one line.
        let shown = if targs.contains('\n') {
            "::<…>"
        } else {
            targs
        };
        let msg = format!(
            "type arguments follow the function's name, not its type's: write `{method}{shown}(…)`"
        );
        let mut e = SurfaceError::new(SRule::Parse, self.span(), msg);
        if self.is_sym_at(2, Sym::LParen) {
            let end = self.peek_at(1).hi;
            let moved = Span {
                lo: at,
                hi: self.prev_hi,
                ..self.span()
            };
            e.fix = Some(Box::new(super::super::super::EditFix {
                title: format!("write `{method}{shown}`"),
                applicable: true,
                edits: vec![(moved, String::new()), (self.point(end), targs.to_string())],
            }));
        }
        e
    }

    /// `name(::name)*[::<τ̄>]`: what `new` and `with` name.
    fn generic_path(&mut self) -> PResult<()> {
        self.ident()?;
        while self.is_sym(Sym::ColonColon) && self.peek_at(1).kind == TokenKind::Ident {
            self.bump();
            self.ident()?;
        }
        if self.eat_sym(Sym::ColonColon) {
            self.targs_required()?;
        }
        Ok(())
    }

    /// `x.f.0`: a local and a path of its fields.
    fn field_path(&mut self) -> PResult<()> {
        let m = self.begin();
        self.sub(SyntaxKind::ExprName, Self::name)?;
        let depth = self.depth;
        let mut r = Ok(());
        while r.is_ok() && self.is_sym(Sym::Dot) {
            self.descend()?;
            self.bump();
            let field = self.peek().kind;
            if matches!(field, TokenKind::Int(_, None) | TokenKind::Float(None)) {
                self.bump();
            } else {
                r = self.name();
            }
            self.end(m, SyntaxKind::ExprField);
        }
        self.depth = depth;
        r
    }

    /// Whether the `with` at the cursor, after a closure's parameters, starts its body and not
    /// its row: a handler with a binder, `::<…>`, capabilities or arguments, none of which an
    /// effect of a row takes. `with H { … }` alone is a row.
    fn with_is_body(&self) -> bool {
        if self.is_sym_at(2, Sym::Assign) {
            return true;
        }
        let mut at = 2;
        while self.is_sym_at(at, Sym::ColonColon) && self.peek_at(at + 1).kind == TokenKind::Ident {
            at += 2;
        }
        self.is_sym_at(at, Sym::ColonColon)
            || self.is_sym_at(at, Sym::LBracket)
            || self.is_sym_at(at, Sym::LParen)
    }

    /// A block where a struct literal is allowed again: a construct's body.
    fn body_block(&mut self) -> PResult<()> {
        self.with_struct_lit(true, Self::block)
    }

    /// `{ … }` as an expression: a block expression, `else { … }`, a closure's block body.
    fn block_expr(&mut self) -> PResult<()> {
        self.sub(SyntaxKind::ExprBlock, Self::body_block)
    }

    /// The condition of an `if` or a `while`: an expression, or an `&&` chain some operand of
    /// which is a `let pattern = scrutinee` (`and_operand`).
    fn cond(&mut self) -> PResult<()> {
        self.with_struct_lit(false, |p| {
            p.in_cond = true;
            p.expr()?;
            if p.saw_let
                && let TokenKind::Sym(Sym::OrOr | Sym::QuestionQuestion | Sym::DotDot) =
                    p.peek().kind
            {
                return p.err_here(LET_OPERAND);
            }
            Ok(())
        })
    }

    /// What a `match` tests: `&[mut] place` when it borrows, else an expression.
    fn scrutinee(&mut self) -> PResult<()> {
        if self.eat_sym(Sym::Amp) {
            self.eat_kw("mut");
            self.with_struct_lit(false, |p| p.nested(Self::unary_expr))
        } else {
            self.expr_no_struct()
        }
    }

    fn if_expr(&mut self) -> PResult<()> {
        self.bump_kw();
        self.cond()?;
        self.body_block()?;
        if self.eat_kw("else") {
            if self.is_kw("if") {
                self.nested(|p| p.sub(SyntaxKind::ExprIf, Self::if_expr))?;
            } else {
                self.block_expr()?;
            }
        }
        Ok(())
    }

    /// `{ [f]: e [,] }` of a reflected literal.
    fn reflect_lit_body(&mut self) -> PResult<()> {
        self.with_struct_lit(true, |p| {
            p.expect_sym(Sym::LBrace)?;
            if p.eat_sym(Sym::RBrace) {
                return Ok(());
            }
            p.expect_sym(Sym::LBracket)?;
            p.ident()?;
            p.expect_sym(Sym::RBracket)?;
            p.expect_sym(Sym::Colon)?;
            p.expr()?;
            p.eat_sym(Sym::Comma);
            p.expect_sym(Sym::RBrace)
        })
    }

    /// `comptime match [&[mut]] x { [v](p) => e [,] }`: one arm.
    fn reflect_match_expr(&mut self) -> PResult<()> {
        self.bump_kw();
        self.bump_kw();
        self.scrutinee()?;
        self.with_struct_lit(true, |p| {
            p.expect_sym(Sym::LBrace)?;
            p.sub(SyntaxKind::Arm, |p| {
                p.pattern()?;
                p.expect_sym(Sym::FatArrow)?;
                p.expr_or_assign()
            })?;
            p.eat_sym(Sym::Comma);
            p.expect_sym(Sym::RBrace)
        })
    }

    fn match_expr(&mut self) -> PResult<()> {
        self.bump_kw();
        self.scrutinee()?;
        self.with_struct_lit(true, |p| {
            p.expect_sym(Sym::LBrace)?;
            while !p.is_sym(Sym::RBrace) && !p.is_eof() {
                let mut ended = false;
                p.sub(SyntaxKind::Arm, |p| {
                    p.pattern()?;
                    if p.is_kw("if") {
                        p.sub(SyntaxKind::ArmGuard, |p| {
                            p.bump_kw();
                            p.expr()
                        })?;
                    }
                    p.expect_sym(Sym::FatArrow)?;
                    if !p.starts_blocklike() {
                        return p.expr_or_assign();
                    }
                    p.on_abort_chain(Self::arm_block)?;
                    ended = matches!(p.children.last(), Some(Child::Node(n)) if Self::is_blocklike_kind(n.kind));
                    Ok(())
                })?;
                if p.eat_sym(Sym::Comma) || ended && p.pattern_at() {
                    continue;
                }
                if ended && !p.is_sym(Sym::RBrace) {
                    return p.err_here(
                        "a `match` arm whose body starts with a block ends at its `}`: to go on with an operator, write the block in parentheses, `(if c { a } else { b }) + 1`",
                    );
                }
                if !p.is_sym(Sym::RBrace) {
                    return p.expected("`,` before the next arm, or `}`");
                }
            }
            p.expect_sym(Sym::RBrace)
        })
    }

    /// The body of an arm that starts with a block, which ends it as it ends a statement: only
    /// `.` and `?` continue it, for `[`, `(`, `-` and `&` start the next arm's pattern.
    fn arm_block(&mut self) -> PResult<()> {
        let m = self.begin();
        self.primary_expr()?;
        match self.is_sym(Sym::LBracket) {
            true => Ok(()),
            false => self.postfix_tail(m),
        }
    }

    /// Whether a pattern may start here.
    fn pattern_at(&self) -> bool {
        self.range_end_at(0)
            || matches!(
                self.peek().kind,
                TokenKind::Ident
                    | TokenKind::Kw
                    | TokenKind::Str
                    | TokenKind::ByteStr
                    | TokenKind::Sym(
                        Sym::Amp
                            | Sym::AndAnd
                            | Sym::LParen
                            | Sym::LBracket
                            | Sym::DotDot
                            | Sym::DotDotEq
                    )
            )
    }

    pub(super) fn pattern(&mut self) -> PResult<()> {
        self.nested(|p| {
            p.sub(SyntaxKind::Pattern, |p| {
                p.pattern_alt()?;
                while p.eat_sym(Sym::Pipe) {
                    p.pattern_alt()?;
                }
                Ok(())
            })
        })
    }

    pub(super) fn pattern_alt(&mut self) -> PResult<()> {
        self.sub(SyntaxKind::PatternAlt, |p| {
            // `&p` (`&&p` two of them): a borrow, `p` matching what it points to.
            if p.is_sym(Sym::Amp) || p.is_sym(Sym::AndAnd) {
                p.bump();
                if p.is_kw("mut") {
                    let msg =
                        "`&p` matches an `&mut T` as it does an `&T`: write `&p`, without `mut`";
                    p.errors
                        .push(SurfaceError::new(SRule::Parse, p.span(), msg));
                    p.bump_kw();
                }
                return p.pattern_alt();
            }
            // `[v](p)`: the variant a variant-loop binder `v` stands for, the place borrowed as `p`.
            if p.is_sym(Sym::LBracket)
                && p.peek_at(1).kind == TokenKind::Ident
                && p.is_sym_at(2, Sym::RBracket)
                && p.is_sym_at(3, Sym::LParen)
            {
                p.bump();
                p.ident()?;
                p.expect_sym(Sym::RBracket)?;
                p.expect_sym(Sym::LParen)?;
                p.ident()?;
                p.expect_sym(Sym::RParen)?;
                return Ok(());
            }
            // An array or slice: `[p, q, …]`, with at most one rest `..` or `x @ ..` among the
            // elements (`array_elem`); `[v]` alone is also a variant binder's pattern
            // (`build/expr.rs`).
            if p.is_sym(Sym::LBracket) {
                return p.pattern_list(Sym::LBracket, Sym::RBracket, Self::array_elem);
            }
            // `..=b` or `..b`: a range open below.
            if (p.is_sym(Sym::DotDotEq) || p.is_sym(Sym::DotDot)) && p.range_end_at(1) {
                p.bump();
                return p.range_end();
            }
            if p.literal_at(0) {
                p.range_end()?;
                return p.range_tail();
            }
            // `"…"` or `b"…"`: a string literal, tested by equality.
            if matches!(p.peek().kind, TokenKind::Str | TokenKind::ByteStr) {
                p.bump();
                return Ok(());
            }
            // `x @ p`: one alternative bound whole.
            if p.peek().kind == TokenKind::Ident && p.is_sym_at(1, Sym::At) {
                p.stray_mut("pattern binders");
                p.value_name("local")?;
                p.bump();
                return p.pattern_alt();
            }
            if (p.is_kw("_") || p.is_kw("true") || p.is_kw("false"))
                && !p.is_sym_at(1, Sym::ColonColon)
                && !p.is_sym_at(1, Sym::LParen)
            {
                p.bump_kw();
                return Ok(());
            }
            // A tuple: `(p, q, …)`.
            if p.is_sym(Sym::LParen) {
                return p.pattern_list(Sym::LParen, Sym::RParen, Self::pattern);
            }
            p.stray_mut("pattern binders");
            // The first word of a path names a module or an enum.
            match p.is_sym_at(1, Sym::ColonColon) {
                true => p.name()?,
                false => p.value_name("local")?,
            }
            while p.eat_sym(Sym::ColonColon) {
                p.ident()?;
            }
            if p.is_sym(Sym::DotDot) || p.is_sym(Sym::DotDotEq) {
                // `A..=b`, `A..b` or `A..`, `A` a `const`.
                p.range_tail()?;
            } else if p.is_sym(Sym::LParen) {
                p.pattern_list(Sym::LParen, Sym::RParen, Self::pattern)?;
            } else if p.is_sym(Sym::LBrace) && !p.bare_pattern {
                p.struct_pattern_fields()?;
            } else if p.is_sym(Sym::LBrace)
                && (p.is_sym_at(1, Sym::DotDot)
                    || p.peek_at(1).kind == TokenKind::Ident
                        && (p.is_sym_at(2, Sym::Colon) || p.is_sym_at(2, Sym::Comma)))
            {
                return p.err_here(
                    "a struct pattern after `is` in a `for` head, a condition or a `match` scrutinee is parenthesised with its test, `(e is P { … })`: there `{` opens the body",
                );
            }
            Ok(())
        })
    }

    /// Patterns between delimiters, inside which a `{` is a struct pattern's again.
    fn pattern_list(
        &mut self,
        open: Sym,
        close: Sym,
        item: fn(&mut Self) -> PResult<()>,
    ) -> PResult<()> {
        let bare = std::mem::replace(&mut self.bare_pattern, false);
        let r = self.comma_list(open, close, item);
        self.bare_pattern = bare;
        r
    }

    /// One element of an array pattern: a pattern, the rest `..` or `x @ ..`, a `..` that the
    /// element's `,` or the closing `]` ends, or the segment `..[n]` or `x @ ..[n]`. `..`
    /// followed by a range's end is a range open below (`..=b`, `..b`), and `a..` one open above,
    /// whose `a` comes first.
    fn array_elem(&mut self) -> PResult<()> {
        let ends_at = |p: &Self, k: usize| {
            p.is_sym_at(k, Sym::Comma)
                || p.is_sym_at(k, Sym::RBracket)
                || p.is_sym_at(k, Sym::LBracket)
        };
        let named = self.peek().kind == TokenKind::Ident && self.is_sym_at(1, Sym::At);
        let dots = if named { 2 } else { 0 };
        if !(self.is_sym_at(dots, Sym::DotDot) && ends_at(self, dots + 1)) {
            return self.pattern();
        }
        self.sub(SyntaxKind::Pattern, |p| {
            let rest = |p: &mut Self| {
                p.sub(SyntaxKind::PatRest, |p| {
                    p.bump();
                    if p.is_sym(Sym::LBracket) {
                        p.segment_width()?;
                    }
                    Ok(())
                })
            };
            if !named {
                return rest(p);
            }
            p.sub(SyntaxKind::PatternAlt, |p| {
                p.stray_mut("pattern binders");
                p.value_name("local")?;
                p.bump();
                rest(p)
            })
        })
    }

    /// `[n]` of a segment `..[n]`: `n` an integer literal without a suffix, not a byte
    /// literal; a count of 0, or past what a slice pattern holds, is the resolver's
    /// (`pattern/resolve.rs`).
    fn segment_width(&mut self) -> PResult<()> {
        self.expect_sym(Sym::LBracket)?;
        let tok = self.peek();
        let digits = tok.text(self.src).starts_with(|c: char| c.is_ascii_digit());
        match tok.kind {
            TokenKind::Int(_, None) if digits => {
                self.bump();
            }
            TokenKind::Int(n, _) => {
                let msg =
                    format!("a segment's count is a plain integer literal, no suffix: `..[{n}]`");
                self.errors
                    .push(SurfaceError::new(SRule::Parse, self.span(), msg));
                self.bump();
            }
            _ => {
                return self
                    .expected("a segment's count of elements, an integer literal: `x @ ..[4]`");
            }
        }
        self.expect_sym(Sym::RBracket)
    }

    /// Whether an integer, byte or `char` literal, or `-` and an integer (decision 4302), starts
    /// `k` tokens on.
    fn literal_at(&self, k: usize) -> bool {
        matches!(
            self.peek_at(k).kind,
            TokenKind::Int(..) | TokenKind::Char(_)
        ) || (self.is_sym_at(k, Sym::Minus)
            && matches!(self.peek_at(k + 1).kind, TokenKind::Int(..)))
    }

    /// Whether a range pattern's end starts `k` tokens on: a literal, or a `const`'s path.
    fn range_end_at(&self, k: usize) -> bool {
        self.literal_at(k) || self.peek_at(k).kind == TokenKind::Ident
    }

    fn range_end(&mut self) -> PResult<()> {
        if self.peek().kind == TokenKind::Ident {
            self.ident()?;
            while self.eat_sym(Sym::ColonColon) {
                self.ident()?;
            }
            return Ok(());
        }
        if self.is_sym(Sym::Minus) {
            self.bump();
        }
        self.bump();
        Ok(())
    }

    /// What may follow the first end of a range: `..=b`, `..b` or `..`, open above.
    fn range_tail(&mut self) -> PResult<()> {
        if self.eat_sym(Sym::DotDotEq) {
            if !self.range_end_at(0) {
                return self.expected(
                    "an integer, byte or `char` literal, or a `const`: `a..=b`, or `a..`",
                );
            }
            return self.range_end();
        }
        if self.eat_sym(Sym::DotDot) && self.range_end_at(0) {
            return self.range_end();
        }
        Ok(())
    }

    /// `{ f: p, g, .. }` of a struct pattern: `g` alone is `g: g`, and `..`, last, stands for
    /// every field not named (surface.md §5 "Patterns").
    fn struct_pattern_fields(&mut self) -> PResult<()> {
        self.expect_sym(Sym::LBrace)?;
        while !self.is_sym(Sym::RBrace) && !self.is_eof() {
            if self.eat_sym(Sym::DotDot) {
                break;
            }
            self.sub(SyntaxKind::PatField, |p| {
                p.stray_mut("pattern binders");
                // `{ f }` alone binds a local `f`.
                if !p.is_sym_at(1, Sym::Colon) {
                    p.value_name_at(0, "local");
                }
                p.field_ident("a struct pattern")?;
                if p.eat_sym(Sym::Colon) {
                    p.pattern()?;
                } else if !p.is_sym(Sym::Comma) && !p.is_sym(Sym::RBrace) {
                    return p.expected("`:`, `,` or `}`");
                }
                Ok(())
            })?;
            if !self.eat_sym(Sym::Comma) {
                break;
            }
        }
        self.expect_sym(Sym::RBrace)
    }

    fn loop_expr(&mut self) -> PResult<()> {
        self.bump_kw();
        if self.peek().kind == TokenKind::Label {
            self.bump();
        }
        self.body_block()
    }

    fn while_expr(&mut self) -> PResult<()> {
        self.bump_kw();
        self.cond()?;
        self.body_block()
    }

    /// `comptime for x in variants::<T>() | fields::<T>() | v.fields() { … }`.
    fn field_loop_expr(&mut self) -> PResult<()> {
        self.bump_kw();
        self.expect_kw("for")?;
        self.ident()?;
        self.expect_kw("in")?;
        self.sub(SyntaxKind::FieldDomain, |p| {
            if matches!(p.word(), "variants" | "fields") && p.is_sym_at(1, Sym::ColonColon) {
                p.bump_kw();
                p.bump();
                p.one_targ()?;
            } else {
                p.ident()?;
                p.expect_sym(Sym::Dot)?;
                p.expect_kw("fields")?;
            }
            p.expect_sym(Sym::LParen)?;
            p.expect_sym(Sym::RParen)
        })?;
        self.body_block()
    }

    fn for_expr(&mut self) -> PResult<()> {
        self.bump_kw();
        // `for x in …`, or `for (i, x) in …` with a pattern; `, y in …` clauses after the first
        // make it a lockstep loop, where `lo..` with no end counts.
        let mut lockstep = false;
        loop {
            if self.peek().kind == TokenKind::Ident && self.word_at(1) == "in" {
                self.value_name("local")?;
            } else {
                self.pattern()?;
            }
            self.expect_kw("in")?;
            self.with_range(false, Self::expr_no_struct)?;
            if self.eat_sym(Sym::DotDotEq)
                || (self.eat_sym(Sym::DotDot)
                    && !(self.is_sym(Sym::Comma) || lockstep && self.is_sym(Sym::LBrace)))
            {
                self.expr_no_struct()?;
            }
            if !self.eat_sym(Sym::Comma) {
                break;
            }
            lockstep = true;
        }
        self.body_block()
    }

    fn with_head(&mut self) -> PResult<()> {
        self.bump_kw();
        if self.peek().kind == TokenKind::Ident && self.is_sym_at(1, Sym::Assign) {
            self.bump();
            self.bump();
        }
        self.generic_path()?;
        if self.is_sym(Sym::LBracket) {
            self.cap_args_node()?;
        }
        if self.is_sym(Sym::LParen) {
            self.args_node()?;
        }
        Ok(())
    }

    fn closure_expr(&mut self) -> PResult<()> {
        if self.is_kw("move") {
            self.sub(SyntaxKind::MoveList, |p| {
                p.bump_kw();
                p.comma_list(Sym::LParen, Sym::RParen, |p| {
                    p.sub(SyntaxKind::MoveEntry, |p| {
                        p.ident()?;
                        if p.is_kw("on_abort") {
                            p.bump_kw();
                            p.sub(SyntaxKind::Guard, |p| {
                                if p.is_sym(Sym::LBrace) {
                                    p.block()
                                } else {
                                    p.name()
                                }
                            })?;
                        }
                        Ok(())
                    })
                })
            })?;
        } else {
            self.opt_fn_rparams()?;
        }
        if !self.eat_sym(Sym::OrOr) {
            self.comma_list(Sym::Pipe, Sym::Pipe, |p| {
                p.sub(SyntaxKind::Param, |p| {
                    // A name, or a pattern: an or-pattern only in parentheses, as `|` ends the
                    // parameters.
                    if p.binds_name(&[Sym::Colon, Sym::Comma, Sym::Pipe]) {
                        p.value_name("parameter")?;
                    } else {
                        p.nested(|p| p.sub(SyntaxKind::Pattern, Self::pattern_alt))?;
                    }
                    if p.eat_sym(Sym::Colon) {
                        p.item_ty()?;
                    }
                    Ok(())
                })
            })?;
        }
        let mut ends_fn = false;
        if self.eat_sym(Sym::Arrow) {
            self.closure_ret_ty()?;
            ends_fn = self.ty_ending_in_fn().is_some();
        }
        if !(self.is_kw("with") && self.with_is_body()) {
            self.opt_row()?;
        }
        if self.is_sym(Sym::LBrace) {
            return self.block_expr();
        }
        // `-> fn() -> T within B with E { … }`: the `within B` is the body, which meets `with`.
        let within_body = ends_fn && self.is_kw("within");
        self.expr().map_err(|mut e| {
            if within_body && e.msg.starts_with("expected `{`, found `with`") {
                e.msg.push_str("; a `within B` after a closure's `fn` return type starts its body: to limit the returned type, write it in parentheses, `-> (fn(…) -> T within B with E)`");
            }
            e
        })
    }
}
