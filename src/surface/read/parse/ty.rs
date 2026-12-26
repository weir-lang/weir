//! The type grammar: type and region parameters and their bounds, names and paths, rows,
//! types, bound expressions, fact terms and parameters. It calls the cursor and, for a
//! constant written in place as an array's length, the expression entry `expr`.

use super::*;

/// The keywords starting a limit's components (`bound_term`).
pub(super) const BOUND_COMPONENTS: &[&str] = &["names", "ground", "edges"];

/// Where a type parameter list is written: what its parameters may declare besides bounds.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum TpSite {
    Plain,
    /// An effect's: `= ty`, a default.
    Effect,
    /// A handler's: `E: effect`, an effect parameter.
    Handler,
}

impl<'s> Parser<'s> {
    pub(super) fn opt_tparams(&mut self, site: TpSite) -> PResult<()> {
        if !self.is_sym(Sym::Lt) {
            return Ok(());
        }
        self.sub(SyntaxKind::TParams, |p| {
            p.comma_list(Sym::Lt, Sym::Gt, |p| p.tparam(site))
        })
    }

    /// `r` (a lowercase name: a region), `T [: bounds] [= ty]` (uppercase: a type), or, on a
    /// handler, `E: effect` (an effect parameter, surface.md §3).
    fn tparam(&mut self, site: TpSite) -> PResult<()> {
        self.sub(SyntaxKind::TParam, |p| {
            let region = !starts_upper(p.peek().text(p.src));
            p.decl_name("type parameter")?;
            if p.is_sym(Sym::Colon) && region {
                let msg = "a region parameter takes no bound (a lowercase name is a region, an uppercase one a type)";
                p.errors.push(SurfaceError::new(SRule::Parse, p.span(), msg));
            }
            if p.eat_sym(Sym::Colon) {
                if p.is_kw("effect") {
                    let span = p.span();
                    let m = p.begin();
                    p.bump_kw();
                    p.end(m, SyntaxKind::TBound);
                    if site != TpSite::Handler {
                        let msg = "only a handler takes an effect parameter (`handler H<E: effect>`)";
                        p.errors.push(SurfaceError::new(SRule::Parse, span, msg));
                    }
                    if p.is_sym(Sym::Plus) {
                        return p.err_here("an effect parameter takes no other bound");
                    }
                } else {
                    let mut seen = Vec::new();
                    let mut has_destr = false;
                    loop {
                        p.tbound(&mut seen, &mut has_destr)?;
                        if !p.eat_sym(Sym::Plus) {
                            break;
                        }
                    }
                }
            }
            if p.eat_sym(Sym::Assign) {
                if site != TpSite::Effect {
                    return p.err_here("only effect type parameters may declare a default");
                }
                p.ty()?;
            }
            Ok(())
        })
    }

    pub(super) fn tbound(&mut self, seen: &mut Vec<&'s str>, has_destr: &mut bool) -> PResult<()> {
        let m = self.begin();
        let path = self.begin();
        let (w, span) = match self.ident() {
            Ok(v) => v,
            Err(e) => {
                self.end(m, SyntaxKind::TBound);
                return Err(e);
            }
        };
        let (kind, r) = match w {
            w if Destr::from_name(w).is_some() => {
                let r = if std::mem::replace(has_destr, true) {
                    self.err(span, format!("duplicate destruction bound `{w}`"))
                } else {
                    Ok(())
                };
                (SyntaxKind::TBound, r)
            }
            "copy" | "portable" | "fix" | "owned" | "drops" => {
                let drops = w == "drops";
                if drops {
                    self.mark_kw();
                }
                let r = if seen.contains(&w) {
                    self.err(span, format!("duplicate type bound `{w}`"))
                } else {
                    seen.push(w);
                    if drops { self.qual_name_list() } else { Ok(()) }
                };
                let kind = if drops {
                    SyntaxKind::DropsBound
                } else {
                    SyntaxKind::TBound
                };
                (kind, r)
            }
            "reflect" => {
                self.mark_kw();
                let r = if seen.contains(&w) {
                    self.err(span, "duplicate type bound `reflect`")
                } else {
                    seen.push(w);
                    self.eat_kw("struct");
                    self.opt_list(Sym::LParen, Sym::RParen, Self::qual_name)
                };
                (SyntaxKind::ReflectBound, r)
            }
            "Fn" if self.is_sym(Sym::LParen) => {
                self.mark_kw();
                (SyntaxKind::FnBound, self.fn_bound(span))
            }
            _ => {
                let r = self.path_rest();
                self.end(path, SyntaxKind::QualName);
                (SyntaxKind::TraitBound, r.and_then(|()| self.bound_targs()))
            }
        };
        self.end(m, kind);
        r
    }

    /// A trait bound's `<τ̄, X = U, …>`: its arguments, then any associated types it fixes.
    fn bound_targs(&mut self) -> PResult<()> {
        if !self.is_sym(Sym::Lt) {
            return Ok(());
        }
        self.sub(SyntaxKind::TArgs, |p| {
            p.comma_list(Sym::Lt, Sym::Gt, |p| {
                if p.peek().kind == TokenKind::Ident && p.is_sym_at(1, Sym::Assign) {
                    p.sub(SyntaxKind::AssocArg, |p| {
                        p.ident()?;
                        p.bump();
                        p.ty()
                    })
                } else {
                    p.ty()
                }
            })
        })
    }

    /// `(τ̄) [-> τ]` after `Fn` in a bound: `FnK` for `K` parameters, at most three.
    fn fn_bound(&mut self, at: Span) -> PResult<()> {
        let mut n = 0;
        self.comma_list(Sym::LParen, Sym::RParen, |p| {
            n += 1;
            p.ty()
        })?;
        if self.eat_sym(Sym::Arrow) {
            self.ty()?;
        }
        if n > 3 {
            return self.err(
                at,
                "a closure bound takes at most 3 parameters (`Fn0` to `Fn3`)",
            );
        }
        Ok(())
    }

    /// One identifier.
    pub(super) fn name(&mut self) -> PResult<()> {
        self.ident().map(drop)
    }

    /// `{ name, … }`.
    pub(super) fn ident_list(&mut self) -> PResult<()> {
        self.comma_list(Sym::LBrace, Sym::RBrace, Self::name)
    }

    /// An item named where only an item can be: `name`, `m::name`, `a::b::name`.
    pub(super) fn qual_name(&mut self) -> PResult<()> {
        self.sub(SyntaxKind::QualName, |p| {
            p.ident()?;
            p.path_rest()
        })
    }

    /// The `:: ident` segments after a path's first.
    fn path_rest(&mut self) -> PResult<()> {
        while self.eat_sym(Sym::ColonColon) {
            self.ident()?;
        }
        Ok(())
    }

    /// `{ path, … }`.
    pub(super) fn qual_name_list(&mut self) -> PResult<()> {
        self.comma_list(Sym::LBrace, Sym::RBrace, Self::qual_name)
    }

    pub(super) fn opt_row(&mut self) -> PResult<()> {
        if !self.is_kw("with") {
            return Ok(());
        }
        self.row(|p| {
            p.bump_kw();
            Ok(())
        })
    }

    /// A row's atoms after the token `head` takes, `with` or a `row` item's `=`.
    pub(super) fn row(&mut self, head: impl FnOnce(&mut Self) -> PResult<()>) -> PResult<()> {
        self.sub(SyntaxKind::Row, |p| {
            head(p)?;
            loop {
                p.row_atom()?;
                if !p.eat_sym(Sym::Comma) {
                    break;
                }
                if p.is_sym(Sym::LBrace) || p.is_sym(Sym::Semi) {
                    break;
                }
            }
            Ok(())
        })
    }

    fn row_atom(&mut self) -> PResult<()> {
        self.sub(SyntaxKind::RowAtom, |p| {
            // `reserve E`: a capability a `pub fn` need not use yet (R-UnusedCap).
            if p.is_kw("reserve") && p.peek_at(1).kind == TokenKind::Ident {
                p.bump_kw();
            }
            if p.peek().kind == TokenKind::Ident && p.is_sym_at(1, Sym::Colon) {
                p.ident()?;
                p.bump();
            }
            p.qual_name()?;
            p.opt_targs()?;
            p.opt_in_region()?;
            p.bound_decl()
        })
    }

    /// Core W's bound grammar: `[ "{" (op ":" kind),* "}" ] (bound_attr | bound_optin | "row" "{" row_atom,* "}" | "inside" "(" name,* ")")*`.
    /// A `{` starts a bound only when followed by `ident :` (else it is the body block).
    fn bound_decl(&mut self) -> PResult<()> {
        let has_op_kinds = self.is_sym(Sym::LBrace)
            && self.peek_at(1).kind == TokenKind::Ident
            && self.is_sym_at(2, Sym::Colon);
        if !has_op_kinds && !self.at_bound_word() {
            return Ok(());
        }
        self.sub(SyntaxKind::BoundDecl, |p| {
            if has_op_kinds {
                p.comma_list(Sym::LBrace, Sym::RBrace, |p| {
                    p.sub(SyntaxKind::BoundOpKind, |p| {
                        p.ident()?;
                        p.expect_sym(Sym::Colon)?;
                        p.kind()?;
                        Ok(())
                    })
                })?;
            }
            let mut seen = Vec::new();
            while p.at_bound_word() {
                let (a, span) = p.ident()?;
                if seen.contains(&a) {
                    return p.err(span, format!("duplicate bound attribute `{a}`"));
                }
                seen.push(a);
                if a == "row" {
                    p.mark_kw();
                    p.sub(SyntaxKind::BoundRow, |p| {
                        p.comma_list(Sym::LBrace, Sym::RBrace, Self::bound_row_atom)
                    })?;
                } else if a == "inside" {
                    p.mark_kw();
                    p.sub(SyntaxKind::BoundInside, |p| {
                        p.comma_list(Sym::LParen, Sym::RParen, Self::name)
                    })?;
                }
            }
            Ok(())
        })
    }

    /// A bound attribute, `row` or `inside` starts here.
    fn at_bound_word(&self) -> bool {
        let w = self.word();
        w == "row"
            || (w == "inside" && self.is_sym_at(1, Sym::LParen))
            || BoundOptIn::ALL.iter().any(|x| x.keyword() == w)
            || BoundAttr::ALL.iter().any(|x| x.keyword() == w)
    }

    fn region(&mut self) -> PResult<()> {
        self.sub(SyntaxKind::Region, Self::name)
    }

    pub(super) fn opt_targs(&mut self) -> PResult<()> {
        if !self.is_sym(Sym::Lt) {
            return Ok(());
        }
        self.targs_required()
    }

    pub(super) fn targs_required(&mut self) -> PResult<()> {
        self.sub(SyntaxKind::TArgs, |p| {
            p.comma_list(Sym::Lt, Sym::Gt, Self::ty)
        })
    }

    pub(super) fn ty(&mut self) -> PResult<()> {
        let item = std::mem::take(&mut self.item_ty);
        let closure_ret = std::mem::take(&mut self.closure_ret);
        self.nested(|p| p.sub(SyntaxKind::Ty, |p| p.ty_inner(item, closure_ret)))
    }

    /// A closure literal's return type: the `fn` types it ends in take no `within`, so a
    /// `within B {` after it is the closure's body, and a limit on the returned type is written
    /// in parentheses, `-> (fn() -> T within B)` (brief r12409 §3.1).
    pub(super) fn closure_ret_ty(&mut self) -> PResult<()> {
        self.closure_ret = true;
        self.ty()
    }

    /// `within BEXPR` before a row, when written: a function's or a `fn` type's limit, which
    /// lowering refuses at every other site that takes a row (owner answer 7).
    pub(super) fn opt_within(&mut self) -> PResult<()> {
        if !self.is_kw("within") {
            return Ok(());
        }
        self.bump_kw();
        self.bound_expr()
    }

    /// A parameter's or field's whole type: a `fn` type's row ends before `name :`, which
    /// starts the next one (`type_row`).
    pub(super) fn item_ty(&mut self) -> PResult<()> {
        self.item_ty = true;
        self.ty()
    }

    /// The row of a `fn` type or a `dyn Fn` (`item`: a parameter's or field's whole type).
    /// After a comma it goes on only where an atom can start, so a list holding the type
    /// needs no parentheses: a name that is no built-in type and, in `item`, not followed by
    /// `:`. A comma before `{` or `;` is the row's own, as an item's row takes it.
    fn type_row(&mut self, item: bool) -> PResult<()> {
        if !self.is_kw("with") {
            return Ok(());
        }
        self.sub(SyntaxKind::Row, |p| {
            p.bump_kw();
            loop {
                p.row_atom()?;
                if !p.is_sym(Sym::Comma) {
                    break;
                }
                if p.is_sym_at(1, Sym::LBrace) || p.is_sym_at(1, Sym::Semi) {
                    p.bump();
                    break;
                }
                if !p.row_goes_on(item) {
                    p.row_end = Some(p.peek_at(1).lo);
                    break;
                }
                p.bump();
            }
            Ok(())
        })
    }

    /// Whether the token after the comma at the cursor starts another atom of a type's row.
    fn row_goes_on(&self, item: bool) -> bool {
        match self.word_at(1) {
            "" | "fn" | "for" => false,
            w if type_word(w) => false,
            _ => !(item && self.is_sym_at(2, Sym::Colon)),
        }
    }

    /// Records the old form `env B` after a `fn` type's row, its keyword at `at` (`before`: where
    /// the token ahead of it ends; `B` ends at `b_hi`), with the fix writing `within B` before the
    /// row's `with` (`with`), or in place of `env` when there is no row. A type `portable` after
    /// `B`, which ends at `portable`, moves with it (`within B portable with row`): left after
    /// the row it would be the last atom's attribute. The text moved is the source's from after
    /// `env` on, comments included; a comment or line break before `env` stays where it is. When
    /// the text deleted spans lines the fix is a suggestion: applied, it would move every line
    /// below it. The fix also parenthesises the type, which starts at `paren`, where a `within`
    /// after it would not be its own: in a closure literal's return type, whose trailing `fn`
    /// types take no `within`, and before a `with` that is the enclosing type's or item's row.
    fn old_env(
        &mut self,
        at: Span,
        before: u32,
        b_hi: u32,
        with: Option<Span>,
        (paren, portable): (Option<u32>, Option<u32>),
    ) {
        let mut edits = Vec::new();
        let mut applicable = true;
        match with {
            Some(w) => {
                let hi = portable.unwrap_or(b_hi);
                let moved = self.src[at.hi as usize..hi as usize].trim_start();
                edits.push((self.point(w.lo), format!("within {moved} ")));
                // The space before `env` goes with it, unless a line break or comment is there.
                let gap = &self.src[before as usize..at.lo as usize];
                let lo = match gap.contains('\n') || gap.contains("//") || gap.contains("/*") {
                    true => at.lo,
                    false => before,
                };
                applicable = !self.src[lo as usize..hi as usize].contains('\n');
                edits.push((Span { lo, hi, ..at }, String::new()));
            }
            None => edits.push((at, "within".to_string())),
        }
        if let Some(lo) = paren {
            edits.insert(0, (self.point(lo), "(".to_string()));
            edits.push((self.point(self.prev_hi), ")".to_string()));
        }
        let msg =
            "a `fn` type's limit is written `within B` before its row: `env B` is its old form";
        self.old_form(at, msg, ("write `within`", applicable), edits);
    }

    fn ty_inner(&mut self, item: bool, closure_ret: bool) -> PResult<()> {
        if self.eat_sym(Sym::Bang) {
            return Ok(());
        }
        if self.eat_sym(Sym::Amp) {
            if self.is_sym(Sym::LBrace) {
                self.sub(SyntaxKind::OriginList, |p| {
                    p.comma_list(Sym::LBrace, Sym::RBrace, |p| {
                        p.sub(SyntaxKind::OriginPath, |p| {
                            p.dotted()?;
                            // An element range of the buffer the path names: `[i]`, `[lo..hi]`.
                            if p.eat_sym(Sym::LBracket) {
                                p.origin_term()?;
                                if p.eat_sym(Sym::DotDot) {
                                    p.origin_term()?;
                                }
                                p.expect_sym(Sym::RBracket)?;
                            }
                            Ok(())
                        })
                    })
                })?;
            }
            self.eat_kw("mut");
            self.item_ty = item;
            self.closure_ret = closure_ret;
            return self.ty();
        }
        if self.is_sym(Sym::LBracket) {
            // `[T; N]` (an inline array) or `[T]` (the unsized view, behind `&`).
            self.bump();
            self.ty()?;
            if self.eat_sym(Sym::Semi) {
                // A literal, or a `usize` `const`: `N`, `m::N`, as tokens; any other expression
                // is a constant written in place (`(PAGE - 16) / 16`), its own node.
                let at = |p: &Self, k| p.is_sym_at(k, Sym::RBracket);
                let path = self.peek().kind == TokenKind::Ident
                    && (at(self, 1) || (self.is_sym_at(1, Sym::ColonColon) && at(self, 3)));
                if matches!(self.peek().kind, TokenKind::Int(..)) && at(self, 1) {
                    self.bump();
                } else if path {
                    self.ident()?;
                    if self.eat_sym(Sym::ColonColon) {
                        self.ident()?;
                    }
                } else {
                    self.expr()?;
                }
            }
            return self.expect_sym(Sym::RBracket);
        }
        // `()`, `(T)` (grouping) or a tuple `(A, B, …)`.
        if self.is_sym(Sym::LParen) {
            self.bump();
            if self.eat_sym(Sym::RParen) {
                return Ok(());
            }
            self.ty()?;
            while self.eat_sym(Sym::Comma) {
                if self.is_sym(Sym::RParen) {
                    break;
                }
                self.ty()?;
            }
            return self.expect_sym(Sym::RParen);
        }
        if (self.is_kw("for") && self.is_sym_at(1, Sym::Lt)) || self.is_kw("fn") {
            let lo = self.peek().lo;
            self.opt_fn_rparams()?;
            self.expect_kw("fn")?;
            self.comma_list(Sym::LParen, Sym::RParen, Self::ty)?;
            if self.eat_sym(Sym::Arrow) {
                self.item_ty = item;
                self.closure_ret = closure_ret;
                self.ty()?;
            }
            if !closure_ret {
                self.opt_within()?;
            }
            // The type's `portable` comes before its row: after the row's last atom, `portable`
            // is that atom's attribute.
            self.eat_kw("portable");
            let with = self.is_kw("with").then(|| self.span());
            self.type_row(item)?;
            let env = self.is_kw("env").then(|| (self.span(), self.prev_hi));
            let mut limit_end = None;
            if env.is_some() {
                self.bump_kw();
                self.bound_expr()?;
                limit_end = Some(self.prev_hi);
            }
            let portable = (env.is_some() && self.eat_kw("portable")).then_some(self.prev_hi);
            if let (Some((at, before)), Some(b_hi)) = (env, limit_end) {
                // A `with` after `env B` was the enclosing type's or item's row: left after
                // `within B`, it would be this type's.
                let paren = (closure_ret || self.is_kw("with")).then_some(lo);
                self.old_env(at, before, b_hi, with, (paren, portable));
            }
            return Ok(());
        }
        // `dyn Fn(τ̄) [-> τ] [with row]`, `dyn FnMut(…)`: a boxed closure's type, `Box`'s argument.
        if self.is_kw("dyn") {
            self.bump_kw();
            if !matches!(self.word(), "Fn" | "FnMut") {
                return self.expected("`Fn` or `FnMut` after `dyn`");
            }
            self.bump_kw();
            self.comma_list(Sym::LParen, Sym::RParen, Self::ty)?;
            if self.eat_sym(Sym::Arrow) {
                self.ty()?;
            }
            self.type_row(false)?;
            // `+ &`: the box may hold borrows (R-Dyn clause 3), Rust's `+ '_`.
            if self.eat_sym(Sym::Plus) {
                self.expect_sym(Sym::Amp)?;
            }
            return Ok(());
        }
        if self.peek().kind != TokenKind::Ident {
            self.no_lifetime()?;
            return self.expected("type");
        }
        let (n, _) = self.ident()?;
        match n {
            "Int" | "Bool" | "char" | "Str" => Ok(()),
            // `Self`, or `Self::X`: an associated type of the trait or impl.
            "Self" => {
                if self.eat_sym(Sym::ColonColon) {
                    self.ident()?;
                }
                Ok(())
            }
            s if IntTy::from_name(s).is_some() || FloatTy::from_name(s).is_some() => Ok(()),
            "Box" => {
                self.one_targ()?;
                self.opt_in_region()
            }
            "Simd" | "Mask" => self.lane_targs(),
            // The file may declare a type of the name itself, with other arguments or none
            // (`hidable_type`): the build asks for the built-in one's (`Builder::hidable`).
            "Cont" | "Queue" | "Slots" if self.is_sym(Sym::Lt) => {
                self.sub(SyntaxKind::TArgs, |p| {
                    p.expect_sym(Sym::Lt)?;
                    p.ty()?;
                    if !(p.is_sym(Sym::Comma) && Kind::from_name(p.word_at(1)).is_some()) {
                        while p.eat_sym(Sym::Comma) && !p.is_sym(Sym::Gt) {
                            p.ty()?;
                        }
                        return p.expect_sym(Sym::Gt);
                    }
                    p.bump();
                    let k = p.kind()?;
                    if !k.suspends() {
                        return p.err_here(
                            "a continuation's kind is `linear` or `once` (its clause's kind)",
                        );
                    }
                    p.expect_sym(Sym::Gt)
                })
            }
            _ => {
                while self.eat_sym(Sym::ColonColon) {
                    self.ident()?;
                }
                self.opt_targs()?;
                self.opt_in_region()
            }
        }
    }

    /// `<ty>`: the one type argument of `Box`, `Ref`, `Gen`, `Rc`, `Atomic`, `Mutex`.
    pub(super) fn one_targ(&mut self) -> PResult<()> {
        self.sub(SyntaxKind::TArgs, |p| {
            p.expect_sym(Sym::Lt)?;
            p.ty()?;
            p.expect_sym(Sym::Gt)
        })
    }

    /// `<ty, N>`: a vector type's lane type and lane count, a literal or a `usize` `const` (`N`,
    /// `m::N`), as `[u8; N]` writes its length (systems.md §18.1).
    pub(super) fn lane_targs(&mut self) -> PResult<()> {
        self.sub(SyntaxKind::TArgs, |p| {
            p.expect_sym(Sym::Lt)?;
            p.ty()?;
            p.expect_sym(Sym::Comma)?;
            if matches!(p.peek().kind, TokenKind::Int(..)) {
                p.bump();
            } else if p.peek().kind == TokenKind::Ident {
                p.ident()?;
                if p.eat_sym(Sym::ColonColon) {
                    p.ident()?;
                }
            } else {
                return p.expected("a lane count (an integer literal or a `const`)");
            }
            p.expect_sym(Sym::Gt)
        })
    }

    fn opt_in_region(&mut self) -> PResult<()> {
        if self.eat_kw("in") {
            self.region()?;
        }
        Ok(())
    }

    /// `for<r, s, …>` before a `fn` type or a closure, when there is one: lowercase names, regions.
    pub(super) fn opt_fn_rparams(&mut self) -> PResult<()> {
        if !self.eat_kw("for") {
            return Ok(());
        }
        self.sub(SyntaxKind::FnRParams, |p| {
            p.comma_list(Sym::Lt, Sym::Gt, |p| {
                let (name, span) = (p.peek().text(p.src), p.span());
                p.decl_name("region parameter")?;
                if starts_upper(name) {
                    let msg = format!(
                        "`for<…>` binds regions, which are lowercase; `{name}` names a type"
                    );
                    p.errors.push(SurfaceError::new(SRule::Parse, span, msg));
                }
                Ok(())
            })
        })
    }

    /// `name(.name)*`.
    fn dotted(&mut self) -> PResult<()> {
        self.ident()?;
        while self.eat_sym(Sym::Dot) {
            self.ident()?;
        }
        Ok(())
    }

    /// `edges {A, S}`.
    fn edges(&mut self) -> PResult<()> {
        self.sub(SyntaxKind::Edges, |p| {
            p.expect_kw("edges")?;
            p.comma_list(Sym::LBrace, Sym::RBrace, |p| match p.word() {
                "A" | "S" => {
                    p.bump_kw();
                    Ok(())
                }
                _ => p.expected("an edge `A` or `S`"),
            })
        })
    }

    /// `BTERM (+ BTERM)*` (effect-bounds.md §4.2): each term a `limit` item's name or written
    /// components, `names`, `ground`, `edges` in that order, at least one.
    pub(super) fn bound_expr(&mut self) -> PResult<()> {
        self.sub(SyntaxKind::BoundExpr, |p| {
            loop {
                p.bound_term()?;
                if !p.eat_sym(Sym::Plus) {
                    return Ok(());
                }
            }
        })
    }

    fn bound_term(&mut self) -> PResult<()> {
        if !BOUND_COMPONENTS.contains(&self.word()) {
            if self.peek().kind != TokenKind::Ident {
                return self.expected("a limit (a `limit` name, `names`, `ground` or `edges`)");
            }
            return self.qual_name();
        }
        self.sub(SyntaxKind::BoundParts, |p| {
            if p.is_kw("names") {
                p.sub(SyntaxKind::BoundNames, |p| {
                    p.bump_kw();
                    match p.word() {
                        "any" => {
                            p.bump_kw();
                            Ok(())
                        }
                        "only" | "except" => {
                            p.bump_kw();
                            p.qual_name_list()
                        }
                        _ => p.expected("`any`, `only` or `except` after `names`"),
                    }
                })?;
            }
            p.bound_ground()?;
            if p.is_kw("edges") {
                p.edges()?;
            }
            Ok(())
        })
    }

    /// `ground [except] {atom, …}`, if it starts here.
    fn bound_ground(&mut self) -> PResult<()> {
        if !self.is_kw("ground") {
            return Ok(());
        }
        self.sub(SyntaxKind::BoundGround, |p| {
            p.bump_kw();
            p.eat_kw("except");
            p.comma_list(Sym::LBrace, Sym::RBrace, |p| {
                if GroundAtom::from_name(p.word()).is_none() {
                    return p.expected(
                        "a ground atom (`heap`, `block`, `io`, `halt`, `thread`, `diverge` or `foreign`)",
                    );
                }
                p.bump_kw();
                Ok(())
            })
        })
    }

    /// One atom of a bound's `row {…}`: an effect or ground atom's name, or a wildcard in a
    /// limit's words, `names any|except {E, …} [ground [except] {g, …}]`, as a `BoundParts`.
    fn bound_row_atom(&mut self) -> PResult<()> {
        if !self.is_kw("names") {
            return self.name();
        }
        self.sub(SyntaxKind::BoundParts, |p| {
            p.sub(SyntaxKind::BoundNames, |p| {
                p.bump_kw();
                match p.word() {
                    "any" => {
                        p.bump_kw();
                        Ok(())
                    }
                    "except" => {
                        p.bump_kw();
                        p.ident_list()
                    }
                    _ => p.expected(
                        "`any` or `except {…}` after `names` in a row (a row's wildcard takes a limit's `names any` or `names except`; the effects it names, it lists itself)",
                    ),
                }
            })?;
            p.bound_ground()
        })
    }

    /// The facts of a `requires` or `invariant` clause, separated by `,` or `&&`.
    pub(super) fn fact_atoms(&mut self) -> PResult<()> {
        loop {
            self.sub(SyntaxKind::FactAtom, Self::fact_atom)?;
            if !self.eat_sym(Sym::Comma) && !self.eat_sym(Sym::AndAnd) {
                return Ok(());
            }
        }
    }

    /// `ensures`' comma-separated chains: each `[V(pat) =>] fact { && fact }`, the guard
    /// scoping the whole chain.
    pub(super) fn ensure_atoms(&mut self) -> PResult<()> {
        loop {
            self.sub(SyntaxKind::FactChain, |p| {
                if p.at_guard() {
                    p.sub(SyntaxKind::FactGuard, |p| {
                        p.pattern()?;
                        p.expect_sym(Sym::FatArrow)
                    })?;
                }
                loop {
                    p.sub(SyntaxKind::FactAtom, Self::fact_atom)?;
                    if !p.eat_sym(Sym::AndAnd) {
                        return Ok(());
                    }
                }
            })?;
            // A trailing `,` ends the list, as a row's does.
            if !self.eat_sym(Sym::Comma)
                || self.is_sym(Sym::LBrace)
                || self.is_sym(Sym::Semi)
                || self.is_kw("where")
            {
                return Ok(());
            }
        }
    }

    /// Whether a payload guard starts here: `V(…) =>`, `E::V(…) =>` or `V { … } =>`, where a term
    /// calling a function (`cap(…) > i`) has no `=>` after its `)`.
    fn at_guard(&self) -> bool {
        let mut k = 0;
        while self.peek_at(k).kind == TokenKind::Ident && self.is_sym_at(k + 1, Sym::ColonColon) {
            k += 2;
        }
        if self.peek_at(k).kind != TokenKind::Ident
            || !self.is_sym_at(k + 1, Sym::LParen) && !self.is_sym_at(k + 1, Sym::LBrace)
        {
            return false;
        }
        let mut depth = 0u32;
        loop {
            match self.peek_at(k).kind {
                TokenKind::Sym(Sym::LParen | Sym::LBrace) => depth += 1,
                TokenKind::Sym(Sym::RParen | Sym::RBrace) => {
                    depth -= 1;
                    if depth == 0 {
                        return self.is_sym_at(k + 1, Sym::FatArrow);
                    }
                }
                TokenKind::Eof => return false,
                _ => {}
            }
            k += 1;
        }
    }

    /// `term op term`, the op one of `< <= > >= == !=`; a chain `term op term op term …` of
    /// one direction, a fact per adjacent pair; or `term in term..term` (`..=`), two facts.
    fn fact_atom(&mut self) -> PResult<()> {
        self.fact_term()?;
        if self.eat_kw("in") {
            self.fact_term()?;
            if !self.eat_sym(Sym::DotDot) && !self.eat_sym(Sym::DotDotEq) {
                return self.expected("`..` or `..=`: `in` tests a range `lo..hi` or `lo..=hi`");
            }
            return self.fact_term();
        }
        let Some(first) = self.cmp_op() else {
            return self.expected("a comparison `<`, `<=`, `>`, `>=`, `==` or `!=`, or `in`");
        };
        self.bump();
        self.fact_term()?;
        while let Some(op) = self.cmp_op() {
            self.chain_step(first, op);
            self.bump();
            self.fact_term()?;
        }
        Ok(())
    }

    /// An expression at additive precedence, with no struct literal or range: a comparison,
    /// `,`, `&&` and the body's `{` end it (surface.md §2 `fact_term`). A block does not start
    /// one, so a trailing `,` before the body is reported at the `{`.
    fn fact_term(&mut self) -> PResult<()> {
        if self.is_sym(Sym::LBrace) {
            return self.expected("a fact term");
        }
        self.sub(SyntaxKind::FactTerm, |p| {
            p.with_struct_lit(false, |p| p.with_range(false, Self::add_expr))
        })
    }

    /// An origin range's bound: an integer literal (`-3` allowed), or `ident(.ident)*` with an
    /// optional `+ INT` or `- INT`; a path ending in `len` may write it as code does, `v.len()`.
    fn origin_term(&mut self) -> PResult<()> {
        self.sub(SyntaxKind::OriginTerm, |p| {
            if p.is_sym(Sym::Minus) {
                p.sub(SyntaxKind::FactSign, |p| {
                    p.bump();
                    Ok(())
                })?;
                return p.int_lit();
            }
            if matches!(p.peek().kind, TokenKind::Int(..)) {
                return p.int_lit();
            }
            p.ident()?;
            let mut last_len = false;
            while p.eat_sym(Sym::Dot) {
                last_len = p.ident()?.0 == "len";
            }
            if last_len && p.eat_sym(Sym::LParen) {
                p.expect_sym(Sym::RParen)?;
            }
            if p.is_sym(Sym::Plus) || p.is_sym(Sym::Minus) {
                p.bump();
                p.int_lit()?;
            }
            Ok(())
        })
    }

    fn int_lit(&mut self) -> PResult<()> {
        if !matches!(self.peek().kind, TokenKind::Int(..)) {
            return self.expected("an integer");
        }
        self.bump();
        Ok(())
    }

    /// `(self, name: T, …)`: a function's parameters, each a pattern too where it has a body to
    /// take it apart in (`body`).
    pub(super) fn params_with_recv(&mut self, allow_recv: bool, body: bool) -> PResult<()> {
        self.expect_sym(Sym::LParen)?;
        if allow_recv && self.at_recv() {
            self.sub(SyntaxKind::Recv, |p| {
                if p.eat_sym(Sym::Amp) {
                    p.eat_kw("mut");
                }
                p.expect_kw("self")
            })?;
            if !self.eat_sym(Sym::Comma) {
                return self.expect_sym(Sym::RParen);
            }
        }
        while !self.is_sym(Sym::RParen) && !self.is_eof() {
            self.fn_param(body)?;
            if !self.eat_sym(Sym::Comma) {
                break;
            }
        }
        self.expect_sym(Sym::RParen)
    }

    fn at_recv(&self) -> bool {
        self.is_kw("self")
            || (self.is_sym(Sym::Amp) && self.word_at(1) == "self")
            || (self.is_sym(Sym::Amp) && self.word_at(1) == "mut" && self.word_at(2) == "self")
    }

    pub(super) fn param(&mut self) -> PResult<()> {
        self.sub(SyntaxKind::Param, Self::field)
    }

    /// `name: ty`, the inside of a `Param`.
    pub(super) fn field(&mut self) -> PResult<()> {
        self.ident()?;
        self.expect_sym(Sym::Colon)?;
        self.item_ty()
    }

    /// `field` of a braced struct, its name no tuple field's (`tuple_field_name`).
    pub(super) fn field_named(&mut self, what: &str) -> PResult<()> {
        self.field_ident(what)?;
        self.expect_sym(Sym::Colon)?;
        self.item_ty()
    }

    /// A clause parameter: `name`, its type the op's, or `name: T`, checked against it.
    pub(super) fn clause_param(&mut self) -> PResult<()> {
        self.sub(SyntaxKind::Param, |p| {
            p.value_name("parameter")?;
            if p.eat_sym(Sym::Colon) {
                p.item_ty()?;
            }
            Ok(())
        })
    }

    /// A handler field: `name: T`, or `mut name: T`, a field its clauses and `finally` may
    /// write (R-SharedState).
    pub(super) fn field_param(&mut self) -> PResult<()> {
        self.sub(SyntaxKind::Param, |p| {
            if p.is_kw("mut") && !p.word_at(1).is_empty() {
                p.bump_kw();
            }
            p.ident()?;
            p.expect_sym(Sym::Colon)?;
            p.item_ty()
        })
    }

    /// A fn-item parameter: `name: &out T` is a `&mut T` the callee must initialise (R-Init).
    fn fn_param(&mut self, body: bool) -> PResult<()> {
        self.sub(SyntaxKind::Param, |p| {
            let pattern = match p.peek().kind {
                TokenKind::Sym(Sym::LParen | Sym::LBracket) => true,
                // Not `&T`, the last atom's type of a row the comma ended (`fn() with E, &T`).
                TokenKind::Sym(Sym::Amp) => {
                    !matches!(p.peek_at(2).kind, TokenKind::Sym(Sym::RParen | Sym::Comma))
                }
                TokenKind::Ident => matches!(
                    p.peek_at(1).kind,
                    TokenKind::Sym(Sym::LParen | Sym::LBrace | Sym::ColonColon)
                ),
                _ => false,
            };
            if !pattern {
                p.value_name("parameter")?;
            } else if body {
                p.nested(|p| p.sub(SyntaxKind::Pattern, Self::pattern_alt))?;
            } else {
                return p.expected(
                    "a parameter's name: a pattern stands where the function has a body",
                );
            }
            p.expect_sym(Sym::Colon)?;
            if p.is_sym(Sym::Amp) && p.word_at(1) == "out" && !matches!(p.word_at(2), "" | "mut") {
                p.bump();
                p.bump_kw();
            }
            p.item_ty()
        })
    }
}
