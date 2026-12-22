//! The type grammar: types, bounds, type and capability parameters, parameters, capability
//! arguments and the fact terms and origins a type or signature writes.

use super::*;

impl Parser {
    pub(super) fn kind(&mut self) -> PResult<Kind> {
        let Some(k) = Kind::from_name(self.word()) else {
            return self.expected("control kind");
        };
        self.bump();
        Ok(k)
    }

    fn edges(&mut self) -> PResult<Edges> {
        let mut e = Edges::default();
        self.comma_list(Sym::LBrace, Sym::RBrace, |p| {
            match p.peek() {
                Tok::Ident(n) if n == "A" => e.a = true,
                Tok::Ident(n) if n == "S" => e.s = true,
                _ => return p.expected("an edge `A` or `S`"),
            }
            p.bump();
            Ok(())
        })?;
        Ok(e)
    }

    /// `BTERM ('+' BTERM)*`: a bound expression (docs/syntax.md "Bounds").
    pub(super) fn bound_expr(&mut self) -> PResult<BoundExpr> {
        let mut terms = vec![self.bound_term()?];
        while self.eat_sym(Sym::Plus) {
            terms.push(self.bound_term()?);
        }
        Ok(BoundExpr { terms })
    }

    /// A bound's name, or its components in order: `names …`, `ground [except] {…}`,
    /// `edges {…}`, at least one.
    fn bound_term(&mut self) -> PResult<BoundTerm> {
        let names = if self.eat_kw("names") {
            let list = |p: &mut Self| {
                p.comma_list(Sym::LBrace, Sym::RBrace, |p| p.named(NameRole::Header))
            };
            Some(if self.eat_kw("any") {
                BoundNames::Any
            } else if self.eat_kw("only") {
                BoundNames::Only(list(self)?)
            } else if self.eat_kw("except") {
                BoundNames::Except(list(self)?)
            } else {
                return self.expected("`any`, `only {…}` or `except {…}` after `names`");
            })
        } else {
            None
        };
        let ground = self.ground_spec()?;
        let edges = self.eat_kw("edges").then(|| self.edges()).transpose()?;
        if names.is_none() && ground.is_none() && edges.is_none() {
            return Ok(BoundTerm::Named(self.named(NameRole::Header)?));
        }
        Ok(BoundTerm::Parts {
            names,
            ground,
            edges,
        })
    }

    /// `ground [except] {a, …}`, if it starts here.
    fn ground_spec(&mut self) -> PResult<Option<GroundSpec>> {
        if !self.eat_kw("ground") {
            return Ok(None);
        }
        let except = self.eat_kw("except");
        let mut atoms = Ground::NONE;
        self.comma_list(Sym::LBrace, Sym::RBrace, |p| {
            let Some(a) = GroundAtom::from_name(p.word()) else {
                return p.expected(
                    "a ground atom (`heap`, `block`, `io`, `halt`, `thread`, `diverge` or `foreign`)",
                );
            };
            p.bump();
            atoms = atoms.with(a);
            Ok(())
        })?;
        Ok(Some(GroundSpec { except, atoms }))
    }

    /// One atom of a capability bound's `row {…}`: an effect or ground atom's name, or a
    /// wildcard, `names any|except {E, …} [ground [except] {g, …}]` (`BoundRowAtom`).
    pub(super) fn row_atom(&mut self) -> PResult<BoundRowAtom> {
        if !self.eat_kw("names") {
            return Ok(BoundRowAtom::Name(self.named(NameRole::Type)?));
        }
        let except = if self.eat_kw("any") {
            None
        } else if self.eat_kw("except") {
            Some(self.comma_list(Sym::LBrace, Sym::RBrace, |p| p.named(NameRole::Header))?)
        } else {
            return self.expected(
                "`any` or `except {…}` after `names` in a row (a row lists the effects it names itself)",
            );
        };
        let ground = self.ground_spec()?;
        Ok(BoundRowAtom::Rest { except, ground })
    }

    /// `[name]`: a region (`_`, the ambient one, lexes as a name) or `finally`'s capability.
    pub(super) fn bracketed_name(&mut self, role: NameRole) -> PResult<String> {
        self.expect_sym(Sym::LBracket)?;
        let r = self.named(role)?;
        self.expect_sym(Sym::RBracket)?;
        Ok(r)
    }

    /// `Tracked`/`Pool` after its name: `[r; T, …]` branded with region `r` (the list may be
    /// empty, `[r;]`), `[T, …]` or nothing unbranded.
    fn owner_ty(&mut self, class: RegionClass) -> PResult<Ty> {
        let branded = self.is_sym(Sym::LBracket)
            && self.name_at(1)
            && matches!(self.toks.get(self.pos + 2), Some((Tok::Sym(Sym::Semi), _)));
        if !branded {
            let ts = self.opt_list(Sym::LBracket, Sym::RBracket, Self::ty)?;
            return Ok(Ty::Owner(class, None, ts));
        }
        self.bump();
        let r = self.named(NameRole::Type)?;
        self.bump();
        let mut ts = Vec::new();
        while !self.is_sym(Sym::RBracket) {
            ts.push(self.ty()?);
            if !self.eat_sym(Sym::Comma) {
                break;
            }
        }
        self.expect_sym(Sym::RBracket)?;
        Ok(Ty::Owner(class, Some(r), ts))
    }

    pub(super) fn ty(&mut self) -> PResult<Ty> {
        self.nested(Self::ty_inner)
    }

    /// `mut` after `&`, if written.
    pub(super) fn mutability(&mut self) -> Mutability {
        Mutability::of(self.eat_kw("mut"))
    }

    fn ty_inner(&mut self) -> PResult<Ty> {
        if self.eat_sym(Sym::Bang) {
            return Ok(Ty::Never);
        }
        if self.eat_sym(Sym::Amp) {
            let m = self.mutability();
            let origs = if self.is_sym(Sym::LBrace) {
                Some(self.comma_list(Sym::LBrace, Sym::RBrace, |p| p.origin_path())?)
            } else {
                None
            };
            return Ok(Ty::Borrow(m, Box::new(self.ty()?), origs));
        }
        if self.is_kw("for") && matches!(self.peek_at(1), Tok::Sym(Sym::Lt)) {
            self.bump();
            let rps = self.region_binders(NameRole::ForBinder)?;
            self.expect_kw("fn")?;
            return self.fn_ty_rest(rps);
        }
        if self.eat_kw("fn") {
            return self.fn_ty_rest(Vec::new());
        }
        // `(T)`: a type in parentheses, which closes the limit slots of the `fn` types it ends in.
        if self.eat_sym(Sym::LParen) {
            let t = self.ty()?;
            self.expect_sym(Sym::RParen)?;
            return Ok(t);
        }
        if !self.name_at(0) {
            return self.expected("type");
        }
        let start = self.span();
        let raw = self.is_raw();
        let n = self.named(NameRole::Type)?;
        if raw {
            return self.named_ty(n);
        }
        if let Some(it) = IntTy::from_name(&n) {
            return Ok(Ty::Fixed(it));
        }
        if let Some(ft) = FloatTy::from_name(&n) {
            return Ok(Ty::Float(ft));
        }
        Ok(match n.as_str() {
            "Unit" => Ty::Unit,
            "Int" => Ty::Int,
            "Bool" => Ty::Bool,
            "char" => Ty::Char,
            "Str" => Ty::Str,
            "Waker" => Ty::Waker,
            "Fd" => Ty::Fd,
            "Group" => Ty::Group,
            // `Atomic` is the type only with `[`; bare, it is an ordinary name.
            "Atomic" if self.is_sym(Sym::LBracket) => self.bracketed_ty(Ty::Atomic)?,
            // `Array[n] T` (R-Array); bare, an ordinary name, as `Atomic` is.
            "Array" if self.is_sym(Sym::LBracket) => {
                self.bump();
                let len =
                    self.len_lit_or_const("an array length (an integer literal or a `const`)")?;
                self.expect_sym(Sym::RBracket)?;
                Ty::Array(len, Box::new(self.ty()?))
            }
            "Bytes" => {
                let text = match self.eat_sym(Sym::LBracket) {
                    true => {
                        let len = self
                            .len_lit_or_const("a byte length (an integer literal or a `const`)")?;
                        self.expect_sym(Sym::RBracket)?;
                        format!("Array[{len}] u8")
                    }
                    false => "Slice u8".to_string(),
                };
                let at = self.close(start);
                let msg =
                    format!("Core W writes consecutive bytes `{text}`: `Bytes` is its old form");
                let fix = ParseFix {
                    title: format!("write `{text}`"),
                    edits: vec![(at, text)],
                };
                return fail_fixed(at, msg, fix);
            }
            "Simd" | "Mask" => {
                self.expect_sym(Sym::LBracket)?;
                let len =
                    self.len_lit_or_const("a lane count (an integer literal or a `const`)")?;
                self.expect_sym(Sym::RBracket)?;
                let lane = match self.peek() {
                    Tok::Ident(l) => IntTy::from_name(l)
                        .map(Lane::Int)
                        .or_else(|| FloatTy::from_name(l).map(Lane::Float)),
                    _ => None,
                };
                let Some(lane) = lane else {
                    return self.expected("a lane type (a fixed-width integer or float type)");
                };
                self.bump();
                match n.as_str() {
                    "Simd" => Ty::Simd(len, lane),
                    _ => Ty::Mask(len, lane),
                }
            }
            "Mutex" => self.bracketed_ty(Ty::Mutex)?,
            "Cont" => self.cont_ty(Ty::Cont)?,
            "Queue" => self.cont_ty(Ty::Queue)?,
            "Slots" => self.cont_ty(Ty::Slots)?,
            "Arena" => {
                let brand = match self.is_sym(Sym::LBracket) {
                    true => Some(self.bracketed_name(NameRole::Type)?),
                    false => None,
                };
                Ty::Owner(RegionClass::Arena, brand, Vec::new())
            }
            "Tracked" => self.owner_ty(RegionClass::Tracked)?,
            "Pool" => self.owner_ty(RegionClass::Pool)?,
            "Box" => {
                let r = self.bracketed_name(NameRole::Type)?;
                if self.eat_kw("dyn") {
                    let m = Mutability::of(self.eat_kw("mut"));
                    let h = DynHolds::of(self.eat_sym(Sym::Amp));
                    // `Box[r] dyn for<s: region> fn(&Ptr[s] T) -> U`: a box whose calls each
                    // instantiate its binders (R-Dyn clause 6).
                    let rps = match self.eat_kw("for") {
                        true => self.region_binders(NameRole::ForBinder)?,
                        false => Vec::new(),
                    };
                    // Its `fn` type declares no limit and no `portable` (R-Dyn), so a `within`
                    // or `portable` after it is the enclosing `fn` type's.
                    self.expect_kw("fn")?;
                    Ty::Dyn(r, m, h, Box::new(self.fn_sig(rps)?))
                } else {
                    Ty::Boxed(r, Box::new(self.ty()?))
                }
            }
            "Ref" => self.region_ty(Ty::RRef)?,
            "Ptr" => self.region_ty(Ty::Ptr)?,
            "Mem" => Ty::Mem(self.bracketed_name(NameRole::Type)?),
            "Slice" => {
                if self.is_sym(Sym::LBracket) {
                    let begin = self.span();
                    self.bracketed_name(NameRole::Type)?;
                    let at = self.close(begin);
                    let fix = ParseFix {
                        title: "remove the slice region".into(),
                        edits: vec![(at, String::new())],
                    };
                    return fail_fixed(at, "a slice names no region; write `Slice T`", fix);
                }
                Ty::Slice(Box::new(self.ty()?))
            }
            "Gen" => self.region_ty(Ty::Gen)?,
            "Rc" => self.region_ty(|r, t| Ty::Rc(Count::Plain, r, t))?,
            "Arc" => self.region_ty(|r, t| Ty::Rc(Count::Atomic, r, t))?,
            _ => self.named_ty(n)?,
        })
    }

    /// A declared type or a type parameter `n`, after its name: `[<τ̄>] [[r]]`.
    fn named_ty(&mut self, n: String) -> PResult<Ty> {
        let args = self.type_args_plain()?;
        let home = self
            .is_sym(Sym::LBracket)
            .then(|| self.bracketed_name(NameRole::Type))
            .transpose()?;
        Ok(Ty::Named(n.into(), home.map(Into::into), args))
    }

    /// A length written in a type: an integer literal, or a `const`'s name (W-Const clause 3).
    fn len_lit_or_const(&mut self, what: &str) -> PResult<Len> {
        let len = match *self.peek() {
            Tok::Int(n) if n >= 0 => Len::Lit(n as u64),
            Tok::IntLit(n, None) => Len::Lit(n),
            Tok::Ident(_) | Tok::Raw(_) => {
                let c = self.named(NameRole::Type)?;
                return Ok(Len::Const(c.into(), None));
            }
            _ => return self.expected(what),
        };
        self.bump();
        Ok(len)
    }

    /// `[T]` after `Atomic` or `Mutex`.
    fn bracketed_ty(&mut self, ctor: fn(Box<Ty>) -> Ty) -> PResult<Ty> {
        self.expect_sym(Sym::LBracket)?;
        let t = self.ty()?;
        self.expect_sym(Sym::RBracket)?;
        Ok(ctor(Box::new(t)))
    }

    /// `[T, k]` after `Cont`, `Queue` or `Slots`: `k` is a suspending kind.
    fn cont_ty(&mut self, ctor: fn(Box<Ty>, Kind) -> Ty) -> PResult<Ty> {
        self.expect_sym(Sym::LBracket)?;
        let t = self.ty()?;
        self.expect_sym(Sym::Comma)?;
        let k = self.kind()?;
        if !k.suspends() {
            return self.err("a continuation's kind is `linear` or `once` (its clause's kind)");
        }
        self.expect_sym(Sym::RBracket)?;
        Ok(ctor(Box::new(t), k))
    }

    /// `[r] T` after a region-indexed constructor (`Box`, `Ref`, …).
    fn region_ty(&mut self, ctor: fn(String, Box<Ty>) -> Ty) -> PResult<Ty> {
        let r = self.bracketed_name(NameRole::Type)?;
        Ok(ctor(r, Box::new(self.ty()?)))
    }

    /// `[caps](T, …) -> U [within B] [portable]` after `fn`, binding regions `rps`. The old
    /// form `env B` is refused with the fix that writes `within B`.
    fn fn_ty_rest(&mut self, rps: Vec<String>) -> PResult<Ty> {
        let mut f = self.fn_sig(rps)?;
        if self.is_kw("env") {
            let at = self.span();
            let fix = ParseFix {
                title: "write `within`".into(),
                edits: vec![(at, "within".into())],
            };
            let msg = "a `fn` type's limit is written `within B`: `env B` is its old form";
            return fail_fixed(at, msg, fix);
        }
        f.limit = self
            .eat_kw("within")
            .then(|| self.bound_expr())
            .transpose()?;
        f.portable = self.eat_kw("portable");
        Ok(Ty::Fn(Box::new(f)))
    }

    /// `[caps](T, …) -> U` after `fn`, binding regions `rps`: a `fn` type with no limit, not
    /// `portable`.
    fn fn_sig(&mut self, rps: Vec<String>) -> PResult<FnTy> {
        let caps = self.opt_list(Sym::LBracket, Sym::RBracket, Self::cap_param)?;
        let ps = self.comma_list(Sym::LParen, Sym::RParen, Self::ty)?;
        self.expect_sym(Sym::Arrow)?;
        let r = self.ty()?;
        Ok(FnTy {
            rparams: rps,
            caps,
            params: ps,
            ret: r,
            limit: None,
            portable: false,
        })
    }

    /// `<r: region, …>` after `for`: the regions a `fn` type or closure binds, recorded as
    /// `role`.
    pub(super) fn region_binders(&mut self, role: NameRole) -> PResult<Vec<String>> {
        self.comma_list(Sym::Lt, Sym::Gt, |p| {
            let r = p.decl_name("region parameter", role)?;
            if p.eat_sym(Sym::Colon) {
                p.expect_kw("region")?;
            }
            Ok(r)
        })
    }

    /// A type and its span.
    pub(super) fn spanned_ty(&mut self) -> PResult<(Ty, Span)> {
        let start = self.span();
        let ty = self.ty()?;
        Ok((ty, self.close(start)))
    }

    /// `<ty, …>` where `<` is present, else empty.
    pub(super) fn type_args_spanned(&mut self) -> PResult<Vec<(Ty, Span)>> {
        self.opt_list(Sym::Lt, Sym::Gt, Self::spanned_ty)
    }

    fn type_args_plain(&mut self) -> PResult<Vec<Ty>> {
        self.opt_list(Sym::Lt, Sym::Gt, Self::ty)
    }

    /// `<T: bounds, …>` on an item declaration; `allow_default` is true only on `effect`.
    pub(super) fn type_params(&mut self, allow_default: bool) -> PResult<Vec<TypeParam>> {
        self.opt_list(Sym::Lt, Sym::Gt, |p| p.type_param(allow_default))
    }

    fn type_param(&mut self, allow_default: bool) -> PResult<TypeParam> {
        let start = self.span();
        let name = self.decl_name("type parameter", NameRole::Decl)?;
        let bound = if self.eat_sym(Sym::Colon) {
            self.type_bound_decl()?
        } else {
            TypeBoundDecl::default()
        };
        let default = if self.eat_sym(Sym::Assign) {
            if !allow_default {
                return self.err("only effect type parameters may declare a default");
            }
            Some(self.spanned_ty()?)
        } else {
            None
        };
        Ok(TypeParam {
            name,
            bound,
            default,
            span: self.close(start),
        })
    }

    fn type_bound_decl(&mut self) -> PResult<TypeBoundDecl> {
        let start = self.span();
        let mut b = TypeBoundDecl::default();
        if self.eat_kw("region") {
            b.sort = ParamSort::Region;
            b.span = Some(self.close(start));
            if !self.is_sym(Sym::Comma) && !self.is_sym(Sym::Gt) {
                return self.expected("`,` or `>` after `region`");
            }
            return Ok(b);
        }
        while !self.is_sym(Sym::Comma) && !self.is_sym(Sym::Gt) && !self.is_sym(Sym::Assign) {
            let span = self.span();
            if !matches!(self.peek(), Tok::Ident(_)) {
                return self.expected("type bound or `>`");
            }
            let w = self.ident()?;
            if let Some(d) = Destr::from_name(&w) {
                if b.destr.replace(d).is_some() {
                    return fail(span, format!("duplicate destruction bound `{w}`"));
                }
                continue;
            }
            let dup = match w.as_str() {
                "copy" => std::mem::replace(&mut b.copy, true),
                "portable" => std::mem::replace(&mut b.portable, true),
                "fix" => std::mem::replace(&mut b.fix, true),
                "owned" => std::mem::replace(&mut b.owned, true),
                "drops" if b.drops.is_none() => {
                    let ds = self.comma_list(Sym::LBrace, Sym::RBrace, |p| {
                        let s = p.span();
                        let n = p.ident()?;
                        Ok((n, p.close(s)))
                    })?;
                    b.drops = Some(ds);
                    false
                }
                "drops" => true,
                "reflect" if b.reflect.is_none() => {
                    let structs_only = self.eat_kw("struct");
                    let traits = if self.is_sym(Sym::LParen) {
                        self.comma_list(Sym::LParen, Sym::RParen, |p| {
                            let s = p.span();
                            let n = p.named(NameRole::Header)?;
                            Ok((n, p.close(s)))
                        })?
                    } else {
                        Vec::new()
                    };
                    b.reflect = Some(ReflectBound {
                        structs_only,
                        traits,
                    });
                    false
                }
                "reflect" => true,
                "canon" if b.canon.is_empty() => {
                    b.canon = self.comma_list(Sym::LParen, Sym::RParen, |p| {
                        let s = p.span();
                        let effect = p.named(NameRole::Header)?;
                        let args = p.type_args_spanned()?;
                        Ok(CanonBound {
                            effect,
                            args,
                            span: p.close(s),
                        })
                    })?;
                    if b.canon.is_empty() {
                        return fail(span, "`canon()` names no trait effect".to_string());
                    }
                    false
                }
                "canon" => true,
                other => return fail(span, format!("unknown type bound `{other}`")),
            };
            if dup {
                return fail(span, format!("duplicate type bound `{w}`"));
            }
        }
        if b.writes_type_bounds() {
            b.span = Some(self.close(start));
        }
        Ok(b)
    }

    pub(super) fn param(&mut self) -> PResult<Param> {
        self.param_held(false, false)
    }

    /// A handler field: `name: T`, or `mut name: T`, a field its clauses and `finally` may
    /// write (R-SharedState).
    pub(super) fn field_param(&mut self) -> PResult<Param> {
        let start = self.span();
        let mutable = self.eat(self.is_kw("mut"));
        let mut p = self.param_held(false, false)?;
        p.mutable = mutable;
        p.span = self.close(start);
        Ok(p)
    }

    /// A function parameter: `name: T`, or `name: &out T`, an out-parameter the checker requires
    /// initialised on every path before return (R-Init). Elsewhere `&out` is a parse error.
    pub(super) fn fn_param(&mut self) -> PResult<Param> {
        self.param_held(false, true)
    }

    /// A parameter; in an op declaration (`op_ok`) a `fn` type may be marked `held` or
    /// `held(g)` (R-Held, clause 11) and a borrow type `keep` (R-HandOut).
    pub(super) fn param_held(&mut self, op_ok: bool, out_ok: bool) -> PResult<Param> {
        let start = self.span();
        let name = self.named(NameRole::Decl)?;
        self.expect_sym(Sym::Colon)?;
        let held = self.eat(
            op_ok
                && self.is_kw("held")
                && (matches!(self.peek_at(1), Tok::Ident(f) if f == "fn" || f == "for")
                    || matches!(self.peek_at(1), Tok::Sym(Sym::LParen))),
        );
        let group = match held && self.eat(self.is_sym(Sym::LParen)) {
            true => {
                let g = self.ident()?;
                self.expect_sym(Sym::RParen)?;
                Some(g)
            }
            false => None,
        };
        let keep =
            self.eat(op_ok && self.is_kw("keep") && matches!(self.peek_at(1), Tok::Sym(Sym::Amp)));
        let out = out_ok
            && self.is_sym(Sym::Amp)
            && matches!(self.peek_at(1), Tok::Ident(f) if f == "out");
        let (ty, ty_span) = if out {
            let ty_start = self.span();
            self.bump();
            self.bump();
            let (inner, _) = self.spanned_ty()?;
            (
                Ty::Borrow(Mutability::Mut, Box::new(inner), None),
                self.close(ty_start),
            )
        } else {
            self.spanned_ty()?
        };
        Ok(Param {
            name,
            ty,
            held,
            keep,
            group,
            mutable: false,
            out,
            span: self.close(start),
            ty_span,
        })
    }

    /// A capability parameter of a `fn` or handler item, which may be `reserve c: E`
    /// (R-UnusedCap clause 4).
    pub(super) fn item_cap_param(&mut self) -> PResult<CapParam> {
        let reserve = self.is_kw("reserve")
            && self.name_at(1)
            && matches!(self.peek_at(2), Tok::Sym(Sym::Colon));
        if reserve {
            self.bump();
        }
        let mut c = self.cap_param()?;
        c.reserve = reserve;
        Ok(c)
    }

    pub(super) fn cap_param(&mut self) -> PResult<CapParam> {
        let start = self.span();
        let name = self.ident()?;
        self.expect_sym(Sym::Colon)?;
        let effect = self.named(NameRole::Type)?;
        let effect_args = self.type_args_spanned()?;
        let region = self
            .is_sym(Sym::LBracket)
            .then(|| self.bracketed_name(NameRole::Type))
            .transpose()?;
        let bound = self.bound_decl()?;
        Ok(CapParam {
            name,
            effect,
            region,
            bound,
            span: self.close(start),
            binder: Some(start),
            effect_args,
            reserve: false,
        })
    }

    /// `{ op: kind, … }`, then bound attributes, `row { … }` and `inside(x, …)`, up to `,` or
    /// `]`.
    fn bound_decl(&mut self) -> PResult<BoundDecl> {
        let start = self.span();
        let mut b = BoundDecl {
            kinds: self.opt_list(Sym::LBrace, Sym::RBrace, |p| {
                let op = p.ident()?;
                p.expect_sym(Sym::Colon)?;
                Ok((op, p.kind()?))
            })?,
            ..BoundDecl::default()
        };
        let mut seen = Vec::new();
        while !self.is_sym(Sym::Comma) && !self.is_sym(Sym::RBracket) {
            let (a, span) = self.attr("bound", &mut seen)?;
            if a == "row" {
                b.row = Some(self.comma_list(Sym::LBrace, Sym::RBrace, Self::row_atom)?);
                continue;
            }
            if a == "inside" {
                b.inside = self.comma_list(Sym::LParen, Sym::RParen, |p| {
                    Ok(match p.is_raw() {
                        true => Inside::Name(p.ident()?),
                        false => Inside::of(&p.ident()?),
                    })
                })?;
                continue;
            }
            if let Some(x) = BoundOptIn::ALL.into_iter().find(|x| x.keyword() == a) {
                b.opt_in.push(x);
                continue;
            }
            match BoundAttr::ALL.into_iter().find(|x| x.keyword() == a) {
                Some(x) => b.attrs.push(x),
                None => return fail(span, format!("unknown bound attribute `{a}`")),
            }
        }
        if !b.is_empty() {
            b.span = Some(self.close(start));
        }
        Ok(b)
    }

    pub(super) fn cap_arg(&mut self) -> PResult<CapArg> {
        let start = self.span();
        let n = self.named(NameRole::Cap)?;
        let kind = if self.eat_sym(Sym::Dot) {
            let which = match self.peek() {
                Tok::Ident(w) if w == "alloc" => RegionCap::Alloc,
                Tok::Ident(w) if w == "free" => RegionCap::Free,
                _ => return self.expected("`alloc` or `free` (what a region supplies)"),
            };
            self.bump();
            CapArgKind::Region(n, which)
        } else {
            CapArgKind::Name(n)
        };
        Ok(CapArg {
            kind,
            span: self.close(start),
        })
    }

    /// An element origin entry: `ident(.ident)*`, optionally `[t]` (element `t`, stored as
    /// `[t, t + 1)`) or `[t1..t2]`.
    fn origin_path(&mut self) -> PResult<OriginPath> {
        let mut path = vec![self.ident()?];
        while self.eat_sym(Sym::Dot) {
            path.push(self.ident()?);
        }
        let range = if self.eat_sym(Sym::LBracket) {
            let lo = self.fact_term()?;
            let hi = if self.eat_sym(Sym::Dot) {
                self.expect_sym(Sym::Dot)?;
                self.fact_term()?
            } else {
                FactTerm {
                    offset: lo.offset + 1,
                    ..lo.clone()
                }
            };
            self.expect_sym(Sym::RBracket)?;
            Some((lo, hi))
        } else {
            None
        };
        Ok(OriginPath { path, range })
    }

    /// `[-] head { (+|-) part }`: a head an integer, a `const` or `ident(.ident)*` (unsigned),
    /// each part an integer or a `const`, with any number of `const`s and one integer at most.
    pub(super) fn fact_term(&mut self) -> PResult<FactTerm> {
        let mut sign = if self.eat_sym(Sym::Minus) {
            Sign::Minus
        } else {
            Sign::Plus
        };
        let mut t = FactTerm::default();
        let mut literal = false;
        loop {
            if matches!(self.peek(), Tok::Int(_) | Tok::IntLit(..)) {
                if literal {
                    return self.expected("a `const` or a path: a fact term adds one integer");
                }
                literal = true;
                t.offset = sign.apply(self.int_lit()?);
            } else {
                let head = t.path.is_empty() && t.consts.is_empty() && !literal;
                let name = self.named(NameRole::Fact)?;
                // A `const` is the integer constant of its value (systems.md §12.3), which
                // `fill_values` writes in.
                if self.consts.contains(&name) {
                    t.consts.push(FactConst {
                        sign,
                        name: Arc::from(name.as_str()),
                        value: None,
                    });
                } else if head && sign == Sign::Plus {
                    t.path.push(name);
                    while self.is_sym(Sym::Dot) && self.name_at(1) {
                        self.bump();
                        t.path.push(self.named(NameRole::Fact)?);
                    }
                } else {
                    return self
                        .expected("an integer or a `const`: a fact term reads one path, first");
                }
            }
            sign = match self.peek() {
                Tok::Sym(Sym::Plus) => Sign::Plus,
                Tok::Sym(Sym::Minus) => Sign::Minus,
                _ => return Ok(t),
            };
            self.bump();
        }
    }

    /// An integer literal's value; a suffix is accepted and ignored.
    fn int_lit(&mut self) -> PResult<i128> {
        let n = match self.peek() {
            Tok::Int(n) => i128::from(*n),
            Tok::IntLit(n, _) => i128::from(*n),
            _ => return self.expected("integer"),
        };
        self.bump();
        Ok(n)
    }
}
