//! Expressions: a block as a `let_`/`seq` chain ending in its tail, places, capability
//! arguments, and each expression form as the model's `KW.Expr`; a form outside the fragment
//! is refused where it is written.

use super::{
    Res, TyAt, W, allocator, free_at, kept_handler, refusing_handler, unbranded_released, user,
};
use crate::syntax::{
    BinOp, Block, Builtin, CapArg, CapArgKind, Expr, ExprKind, FieldInit, Guard, HandlerDecl,
    MatchArm, MatchMode, NewInit, RegionCap, Span, Stmt, Ty, TypeParam, VariantPat,
};

/// Whether expression `e` exports as a bare `unit` (`()`, a unit `const`, a block of nothing
/// else): as a statement it does nothing, and `(); e` is a tail (`W::stmts`).
fn bare_unit(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Unit => true,
        ExprKind::Const(_, v) => matches!(
            v.as_deref().map(|v| (&v.ty, &v.value)),
            Some((Ty::Unit, crate::syntax::Frozen::Unit))
        ),
        ExprKind::Block(b) => {
            b.tail.is_none() && (b.stmts.iter()).all(|s| matches!(s, Stmt::Expr(e) if bare_unit(e)))
        }
        _ => false,
    }
}

/// The bytes of text past which a program is outside the fragment: an arm several variants share
/// is written once for each, so a `match` a few lines long may write gigabytes.
const MAX_TEXT: usize = 64 << 20;

/// The model's name of `op`; `*%` is outside the fragment.
fn binop(op: BinOp) -> Option<&'static str> {
    Some(match op {
        BinOp::WrapAdd => "add",
        BinOp::WrapSub => "sub",
        BinOp::Lt => "lt",
        BinOp::Gt => "gt",
        BinOp::Le => "le",
        BinOp::Ge => "ge",
        BinOp::Eq => "eq",
        BinOp::WrapMul => return None,
    })
}

impl<'p> W<'p> {
    /// The effect of the innermost capability named `c`.
    fn cap_effect(&self, c: &str) -> Option<&str> {
        let mut scope = self.cap_scope.iter().rev();
        scope.find(|(n, ..)| n == c).map(|(_, e, _)| e.as_str())
    }

    /// R-FrameAlloc clause 13 (decisions 5480, 5740): a frame chunk's capability has a `tail`
    /// `alloc`, asked where it is supplied for the frame and inferred into the bounds of the
    /// code supplying it; `KW.check` does not state it, so a program supplying one that may
    /// refuse (`refuses`) stays outside. An owner's `alloc` is `tail`.
    fn frame_cap(&self, c: Option<&CapArg>, what: &str) -> Res {
        let Some(CapArg {
            kind: CapArgKind::Name(n),
            span,
        }) = c
        else {
            return Ok(());
        };
        let mut scope = self.cap_scope.iter().rev();
        if scope
            .find(|(x, ..)| x == n)
            .is_some_and(|(.., refuses)| *refuses)
        {
            let why = format!(
                "{what} capability, whose `alloc` may not be `tail` (R-FrameAlloc clause 13)"
            );
            return self.reject(why, *span);
        }
        Ok(())
    }

    /// Whether the innermost capability named `c` is an `Alloc` or `Free`.
    fn allocator_cap(&self, c: &str) -> bool {
        self.cap_effect(c).is_some_and(allocator)
    }

    /// Counts a use of `x` when it names a capability parameter of the `fn` being written.
    fn note_use(&mut self, x: &str) {
        if self.caps.iter().any(|c| c.name == x) {
            self.cap_uses += 1;
        }
    }

    pub(super) fn block(&mut self, b: &Block) -> Res {
        // A block exports as its statements, so its own span is unwritten; `id` is the checker's.
        let Block {
            stmts,
            tail,
            span: _,
            end,
            id: _,
        } = b;
        self.stmts(stmts, tail.as_deref(), *end)
    }

    /// `ss` followed by `tail`: a `let`'s scope is the rest of its block. A tail is `(); e`:
    /// weir's block yields `!`, borrowing nothing, when its path is dead at its end, as
    /// `KW.check` types a `;` chain, so a lone tail and a `let`'s last scope end alike
    /// (decisions 746, 786). `KW.check` reads `(); e` as a tail, so a block `e` starts a scope
    /// of its own there (decision 2380), and a statement `()`, which does nothing, exports as
    /// nothing rather than as that marker. The marker's `()` carries the line of the block's
    /// closing `}` (`end`), as a block without a tail ends in a `()` there: where its scope ends
    /// (`KW.Check.closeLine`, decision 3770).
    fn stmts(&mut self, ss: &[Stmt], tail: Option<&Expr>, end: Span) -> Res {
        match ss.split_first() {
            None => match tail {
                Some(t) => {
                    self.ctor("seq", t.span);
                    self.key("a");
                    self.ctor("unit", end);
                    self.end_ctor();
                    self.key("b").expr(t)?;
                    self.end_ctor();
                    Ok(())
                }
                None => {
                    self.ctor("unit", end);
                    self.end_ctor();
                    Ok(())
                }
            },
            Some((
                Stmt::Let {
                    name,
                    ty,
                    ty_span,
                    init,
                    span,
                },
                rest,
            )) => {
                self.binder(name, *span)?;
                self.ctor("let_", *span);
                self.field("x", name);
                self.key("ty");
                match ty {
                    Some(t) => self.ty_at(TyAt::Let, t, *ty_span)?,
                    None => self.null(),
                }
                self.key("e").expr(init)?;
                self.key("body").stmts(rest, tail, end)?;
                self.end_ctor();
                Ok(())
            }
            Some((Stmt::Expr(e), rest)) if bare_unit(e) => self.stmts(rest, tail, end),
            Some((Stmt::Expr(e), rest)) => {
                self.ctor("seq", e.span);
                self.key("a").expr(e)?;
                self.key("b").stmts(rest, tail, end)?;
                self.end_ctor();
                Ok(())
            }
        }
    }

    fn exprs(&mut self, es: &[Expr]) -> Res {
        self.list(es, |w, e| w.expr(e))
    }

    /// A place: `x`, `self.f`, `p.f`, `*p`.
    fn place(&mut self, e: &Expr) -> Res {
        match &e.kind {
            ExprKind::Var(x) => {
                self.var_place(x);
            }
            // `self.f`: handler state in a clause or `finally`, the destroyed struct's field in
            // drop glue (`self_field`: weir treats both alike).
            ExprKind::Field(base, f) if matches!(&base.kind, ExprKind::Var(s) if s == "self") => {
                self.wrap("selfField");
                self.field("f", f);
            }
            ExprKind::Field(base, f) if base.is_place() => {
                self.wrap("field");
                self.key("p").place(base)?;
                self.field("f", f);
            }
            ExprKind::Field(..) => {
                self.reject("a field of a temporary where a place is expected", e.span)?;
                return self.expr(e);
            }
            ExprKind::Deref(p, caps) if caps.is_empty() => {
                self.wrap("deref");
                self.key("p").place(p)?;
            }
            // S6 R6: `*[pa] g`, a pool node checked through one `Panic` capability (R-GenCheck
            // clause 6).
            ExprKind::Deref(p, caps) => {
                let [
                    CapArg {
                        kind: CapArgKind::Name(pa),
                        span: _,
                    },
                ] = caps.as_slice()
                else {
                    return self.reject_expr(
                        "`*[…]` with other than one capability name",
                        e.span,
                        e,
                    );
                };
                self.note_use(pa);
                self.wrap("gen");
                self.field("pa", pa);
                self.key("g").place(p)?;
            }
            _ => {
                self.reject("a temporary where a place is expected", e.span)?;
                return self.expr(e);
            }
        }
        self.end_ctor();
        Ok(())
    }

    fn var_place(&mut self, x: &str) {
        self.note_use(x);
        self.wrap("var");
        self.field("x", x);
    }

    /// `c` of a capability argument list; region capabilities are outside the fragment, and so
    /// is an `Alloc` given where `wants(i)` says the `i`th parameter is a `Free`: effect inclusion
    /// (`effect Alloc : Free`, W-Cap clause 7), which `KW.check`'s argument match does not have.
    fn cap_args(&mut self, caps: &[CapArg], wants: impl Fn(usize) -> bool) -> Res {
        self.list(caps.iter().enumerate(), |w, (i, c)| match &c.kind {
            CapArgKind::Name(n) => {
                if wants(i) && w.cap_effect(n) == Some("Alloc") {
                    w.reject("`Alloc` capability for a `Free` parameter", c.span)?;
                }
                w.note_use(n);
                w.str(n);
                Ok(())
            }
            // S6 R5: written `o.alloc`/`o.free` (Syntax.lean `regionCap?`); an `o.alloc` for a
            // `Free` parameter is the inclusion `cap_args` keeps outside for any `Alloc`.
            CapArgKind::Region(o, which) => {
                if wants(i) && *which == RegionCap::Alloc {
                    w.reject("`Alloc` capability for a `Free` parameter", c.span)?;
                }
                // R-BoundSupply clause 3 (decision 5860): an owner's `alloc` capability's clause
                // row holds its backings' atoms and rows, where `KW.check`'s is empty; a written
                // `row` bound reads it, wherever the capability is handed on to.
                if *which == RegionCap::Alloc && w.row_bound {
                    w.reject(
                        "an owner's `alloc` supplied, and a written `row` bound (R-BoundSupply clause 3)",
                        c.span,
                    )?;
                }
                w.note_use(o);
                w.str(&c.kind.to_string());
                Ok(())
            }
        })
    }

    /// Opens `V(args)` (`bare`: written `V`, no parentheses); a prelude enum's variant is outside.
    fn variant(&mut self, v: &str, bare: bool, args: &[Expr], span: Span) -> Res {
        let decl = self.ix.variant_of(v);
        if let Some(e) = decl {
            self.note_name(&e.name);
        }
        if let Some(e) = decl.filter(|e| !user(e.span)) {
            self.reject(format_args!("prelude enum `{}`", e.name), span)?;
        }
        self.ctor("variant", span);
        self.field("v", v);
        self.key("bare").bool(bare);
        self.key("args").exprs(args)
    }

    /// Opens the literal `name { fields }`; the caller `end_ctor`s.
    fn struct_lit(&mut self, name: &str, fields: &[FieldInit], span: Span) -> Res {
        self.note_name(name);
        if self.ix.structs(name).iter().any(|s| !user(s.span)) {
            self.reject(format_args!("prelude struct `{name}`"), span)?;
        }
        let declared = self.ix.structs(name).iter().any(|s| !s.fields.is_empty());
        if fields.is_empty() && !declared {
            self.ctor("structLit", span);
            self.field("name", name);
        } else {
            // `structLit` names a fieldless struct (Syntax.lean), so its proofs stand as they are.
            self.ctor("fieldLit", span);
            self.field("name", name);
            self.key("fields").list(
                fields,
                |w,
                 FieldInit {
                     name,
                     span,
                     value: _,
                 }| {
                    w.open('[');
                    w.str(name);
                    w.line_val(*span);
                    w.close(']');
                    Ok(())
                },
            )?;
            self.key("args").list(fields, |w, f| w.expr(&f.value))?;
        }
        Ok(())
    }

    pub(super) fn expr(&mut self, e: &Expr) -> Res {
        let span = e.span;
        if self.out.len() > MAX_TEXT {
            return self.reject("a program whose text passes 64 MiB", span);
        }
        // W-Type clause 13's capability sentence reads the capability graph of the whole
        // program, which `KW.check` does not transcribe (decision 15430).
        if self.growing.contains(&span) {
            self.reject("instance-growing recursion (W-Type clause 13)", span)?;
        }
        match &e.kind {
            ExprKind::Unit => self.ctor("unit", span),
            ExprKind::Int(n) => {
                self.ctor("int", span);
                self.key("n").num(n);
            }
            ExprKind::IntLit(_, Some(it)) => {
                return self.reject(format_args!("`{it}` literal"), span);
            }
            ExprKind::IntLit(_, None) => {
                return self.reject("fixed-width integer literal", span);
            }
            ExprKind::FloatLit(..) => return self.reject("float literal", span),
            ExprKind::Char(_) => return self.reject("character literal", span),
            ExprKind::ByteStr(_) => return self.reject("byte string literal", span),
            ExprKind::Hole(..) => return self.reject_expr("typed hole", span, e),
            ExprKind::Within(..) => return self.reject_expr("`within` block", span, e),
            ExprKind::Uninit => return self.reject("uninitialised `let`", span),
            // A `const` is its value, a literal (systems.md §12.8); other values are outside.
            ExprKind::Const(c, v) => {
                self.note_name(c);
                match v.as_deref().map(|v| (&v.ty, &v.value)) {
                    Some((Ty::Unit, crate::syntax::Frozen::Unit)) => self.ctor("unit", span),
                    Some((Ty::Bool, crate::syntax::Frozen::Bool(b))) => {
                        self.ctor("bool", span);
                        self.key("b").bool(*b);
                    }
                    Some((Ty::Int, crate::syntax::Frozen::Int(n))) => {
                        let n = i64::try_from(*n).expect("an `Int` value");
                        self.ctor("int", span);
                        self.key("n").num(n);
                    }
                    Some((Ty::Str, crate::syntax::Frozen::Str(s))) => {
                        self.ctor("str", span);
                        self.field("s", s);
                    }
                    Some((t, _)) => {
                        return self.reject(format_args!("`const` `{c}` of type `{t}`"), span);
                    }
                    None => {
                        return self.reject(format_args!("`const` `{c}` without a value"), span);
                    }
                }
            }
            ExprKind::Bool(b) => {
                self.ctor("bool", span);
                self.key("b").bool(*b);
            }
            ExprKind::Str(s) => {
                self.ctor("str", span);
                self.field("s", s);
            }
            ExprKind::Var(x) if self.ix.variant_of(x).is_some() => {
                self.variant(x, true, &[], span)?;
            }
            // `e.f` of a temporary: the field moves out and the rest is dropped.
            ExprKind::Field(base, f) if !base.is_place() => {
                self.ctor("project", span);
                self.key("e").expr(base)?;
                self.field("f", f);
            }
            ExprKind::Var(_) | ExprKind::Field(..) | ExprKind::Deref(..) => {
                self.ctor("read", span);
                self.key("p").place(e)?;
            }
            ExprKind::StructLit(name, targs, fields) => {
                if !targs.is_empty() {
                    self.reject_targs("type argument", targs, span)?;
                }
                self.struct_lit(name, fields, span)?;
            }
            ExprKind::Borrow(_, x) if x.is_static(&|n| self.ix.variant_of(n).is_some()) => {
                return self.reject("borrow of a constant", span);
            }
            ExprKind::Borrow(m, p) => {
                self.ctor(if m.is_mut() { "borrowMut" } else { "borrow" }, span);
                self.key("p").place(p)?;
            }
            ExprKind::Assign(p, v) => {
                self.ctor("assign", span);
                self.key("p").place(p)?;
                self.key("e").expr(v)?;
            }
            ExprKind::Call {
                callee,
                targs,
                caps,
                args,
            } => {
                let fd = self.ix.fn_named(callee);
                self.note_name(callee);
                // S6 R6a: a type argument's owner brand behind a borrow is a hole the argument
                // fills (W-Type clause 17), which `KW.check` does not transcribe.
                if let Some((_, s)) = (targs.iter())
                    .find(|(t, _)| matches!(t, Ty::Borrow(_, t, _) if unbranded_released(t)))
                {
                    self.reject(
                        "type argument borrowing an unbranded tracked or pool owner",
                        *s,
                    )?;
                }
                // Type arguments only of a user `fn`, one per type parameter (W-TypeArity is not
                // transcribed).
                let tparams = (fd.filter(|f| user(f.span)))
                    .map_or(0, |f| TypeParam::types(&f.tparams).count());
                if !targs.is_empty() && targs.len() != tparams {
                    self.reject_targs("type argument", targs, span)?;
                } else if targs.len() != tparams {
                    self.reject("type argument count", span)?;
                }
                let builtin = Builtin::from_name(callee);
                // S6 R5: an arena over a capability (R6c: or over a region capability
                // `x.alloc`, written as `cap_args` writes one), and a value placed in the region
                // of an owner operand that is a place (R-Home clause 6).
                match (builtin, caps.as_slice(), args.as_slice()) {
                    // The machine runs no user backing's clause in the middle of a refill or a
                    // release (decision 3782), so an owner in a program with a user allocator,
                    // which may back it, stays outside.
                    (Some(Builtin::Arena | Builtin::TrackedArena | Builtin::Pool), [_], [])
                        if self.allocators =>
                    {
                        return self.reject_expr("owner beside a user allocator handler", span, e);
                    }
                    (Some(Builtin::Arena), [c], []) => {
                        let c = match &c.kind {
                            CapArgKind::Name(c) => {
                                self.note_use(c);
                                c.clone()
                            }
                            CapArgKind::Region(o, _) => {
                                self.note_use(o);
                                c.kind.to_string()
                            }
                        };
                        self.ctor("arena", span);
                        self.field("c", &c);
                        self.end_ctor();
                        return Ok(());
                    }
                    (Some(Builtin::Arena), ..) => {
                        return self.reject_expr("`arena` arity", span, e);
                    }
                    (Some(b @ (Builtin::AllocRef | Builtin::LeakRef)), [], [o, v]) => {
                        self.owner_operand(o)?;
                        self.ctor("allocRef", span);
                        self.key("leak").bool(b == Builtin::LeakRef);
                        self.key("o").place(o)?;
                        self.key("e").expr(v)?;
                        self.end_ctor();
                        return Ok(());
                    }
                    // S6 R6: tracked arenas and pools over a capability (as `arena`), and the
                    // pool operations, whose owner operand is any place (R-GenCheck clause 4).
                    (Some(b @ (Builtin::TrackedArena | Builtin::Pool)), [c], []) => {
                        let CapArgKind::Name(c) = &c.kind else {
                            return self.reject(
                                format_args!("`{callee}` over a region capability"),
                                c.span,
                            );
                        };
                        self.note_use(c);
                        // A release reads the stored values' glue rows (`drop_row`'s `get`s,
                        // `value_gets`): glue reaching a peer through a home-relative field is
                        // R-RegionRef, which `KW.check` does not transcribe.
                        if self.ix.home_field {
                            return self.reject(
                                "tracked or pool owner beside a struct with a `home` field",
                                span,
                            );
                        }
                        let ctor = if b == Builtin::Pool {
                            "pool"
                        } else {
                            "tracked"
                        };
                        self.ctor(ctor, span);
                        self.field("c", c);
                        self.end_ctor();
                        return Ok(());
                    }
                    (Some(Builtin::TrackedArena | Builtin::Pool), ..) => {
                        return self.reject_expr(format_args!("`{callee}` arity"), span, e);
                    }
                    (Some(Builtin::Gen(op)), _, _) => return self.gen_op(op, caps, args, span),
                    _ => {}
                }
                if builtin.is_some() && !caps.is_empty() {
                    self.reject(format_args!("`{callee}` with capabilities"), span)?;
                }
                if self.ix.variant_of(callee).is_some() {
                    if !caps.is_empty() {
                        self.reject("variant with capabilities", span)?;
                    }
                    self.variant(callee, false, args, span)?;
                    self.end_ctor();
                    return Ok(());
                }
                match (builtin, args.as_slice()) {
                    (Some(b @ (Builtin::Coin | Builtin::Queue)), []) => self.ctor(b.name(), span),
                    (Some(Builtin::Push), [q, k]) => {
                        let ExprKind::Var(k) = &k.kind else {
                            return self.reject_expr("`push` of a temporary", k.span, e);
                        };
                        self.ctor("push", span);
                        self.key("q").place(q)?;
                        self.field("k", k);
                    }
                    (Some(Builtin::Pop), [p]) => {
                        self.ctor("pop", span);
                        self.key("q").place(p)?;
                    }
                    (Some(Builtin::DropEmpty), [p]) => {
                        self.ctor("dropEmpty", span);
                        self.key("q").place(p)?;
                    }
                    (
                        Some(
                            Builtin::Coin
                            | Builtin::Queue
                            | Builtin::Push
                            | Builtin::Pop
                            | Builtin::DropEmpty,
                        ),
                        _,
                    ) => {
                        return self.reject_expr(format_args!("`{callee}` arity"), span, e);
                    }
                    (Some(_), _) => return self.reject_expr(format_args!("`{callee}()`"), span, e),
                    (None, _) => {
                        // R-FrameAlloc clauses 5, 14: the `Alloc` the call supplies for its
                        // callee's frame.
                        let frames = self.literals.map(|l| &l.frames);
                        if let Some(&j) = frames.and_then(|f| f.get(&e.id)) {
                            self.frame_cap(caps.get(j), "a callee frame's")?;
                        }
                        self.ctor("call", span);
                        self.field("f", callee);
                        self.key("targs").list(targs, |w, (t, s)| {
                            w.open('[');
                            w.ty(t, *s)?;
                            w.line_val(*s);
                            w.close(']');
                            Ok(())
                        })?;
                        self.key("caps")
                            .cap_args(caps, |i| fd.is_some_and(|f| free_at(&f.caps, i)))?;
                        self.key("args").exprs(args)?;
                    }
                }
            }
            ExprKind::Perform { cap, op, args } => {
                if self.allocator_cap(cap) && !self.allocators {
                    self.reject("allocator op", span)?;
                }
                self.note_use(cap);
                self.ctor("perform", span);
                self.field("c", cap);
                self.field("op", op);
                self.key("args").exprs(args)?;
            }
            ExprKind::If(c, t, f) => {
                self.ctor("if_", span);
                self.key("c").expr(c)?;
                self.key("t").block(t)?;
                self.key("e").block(f)?;
            }
            ExprKind::With {
                cap,
                handler,
                handler_span,
                targs,
                caps,
                args,
                body,
            } => {
                if !targs.is_empty() {
                    self.reject_targs("type argument", targs, span)?;
                }
                self.note_name(handler);
                let left_out = self.ix.handlers(handler).iter().any(|h| !kept_handler(h));
                if left_out {
                    self.reject(format_args!("prelude handler `{handler}`"), *handler_span)?;
                }
                let hd = self.ix.handlers(handler).first().copied();
                // R-FrameAlloc clauses 6, 8, 14: the first Δ_inst `Alloc` of a handler whose
                // clause resumes or cancels outside its tail position.
                let nests = |h: &HandlerDecl| {
                    (h.clauses.iter()).any(|c| crate::check::drives_outside_tail(&c.body))
                };
                let alloc = |h: &HandlerDecl| (h.caps.iter()).position(|c| c.effect == "Alloc");
                if let Some(j) = hd.filter(|h| nests(h)).and_then(alloc) {
                    self.frame_cap(caps.get(j), "a nested clause frame's")?;
                }
                self.binder(cap, span)?;
                self.installs = true;
                self.ctor("with_", span);
                self.field("c", cap);
                self.field("h", handler);
                self.key("caps")
                    .cap_args(caps, |i| hd.is_some_and(|h| free_at(&h.caps, i)))?;
                self.key("args").exprs(args)?;
                let effect = hd.map_or_else(String::new, |h| h.effect.clone());
                self.cap_scope
                    .push((cap.clone(), effect, hd.is_some_and(refusing_handler)));
                self.key("body").block(body)?;
                self.cap_scope.pop();
            }
            ExprKind::New {
                cap,
                name,
                targs,
                init,
            } => {
                if !targs.is_empty() {
                    self.reject_targs("type argument", targs, span)?;
                }
                let c = match &cap.kind {
                    CapArgKind::Name(c) => c,
                    CapArgKind::Region(o, _) => o,
                };
                self.note_use(c);
                self.ctor("new", span);
                self.field("c", &cap.kind.to_string());
                self.key("e");
                match init {
                    NewInit::Struct(fields) => self.struct_lit(name, fields, span)?,
                    NewInit::Variant(args) => {
                        let given = args.as_deref().unwrap_or(&[]);
                        self.variant(name, args.is_none(), given, span)?;
                    }
                    NewInit::Value(v) => {
                        self.reject("`new[c] (e)`", span)?;
                        self.expr(v)?;
                    }
                }
                self.end_ctor();
            }
            ExprKind::Activate { region, body } => {
                self.note_use(region);
                self.ctor("activate", span);
                self.field("o", region);
                self.key("body").block(body)?;
            }
            ExprKind::Loop(..) => return self.reject_expr("`loop`", span, e),
            ExprKind::For { .. } => return self.reject_expr("`for`", span, e),
            ExprKind::Return(_) => return self.reject_expr("`return`", span, e),
            ExprKind::Break(..) => return self.reject_expr("`break`", span, e),
            ExprKind::Continue(_) => return self.reject_expr("`continue`", span, e),
            ExprKind::Shield(_) => return self.reject_expr("`shield`", span, e),
            ExprKind::ArrayLit(_) => return self.reject_expr("array literal", span, e),
            ExprKind::Unsafe(_) => return self.reject_expr("`unsafe`", span, e),
            ExprKind::Par { .. } => return self.reject_expr("`par`", span, e),
            ExprKind::Dyn { .. } => return self.reject_expr("`dyn` closure", span, e),
            ExprKind::Closure { .. } => return self.reject_expr("closure", span, e),
            ExprKind::WithCanon { .. } => {
                return self.reject_expr("`canon` installation", span, e);
            }
            ExprKind::FieldLoop { .. } => return self.reject_expr("`comptime for`", span, e),
            ExprKind::ReflectField(..) => {
                return self.reject_expr("reflected field `x.[f]`", span, e);
            }
            ExprKind::Reflect(_) => return self.reject_expr("reflected name or index", span, e),
            ExprKind::VariantMatch { .. } => return self.reject_expr("reflected `match`", span, e),
            ExprKind::ReflectLit { .. } => return self.reject_expr("reflected literal", span, e),
            ExprKind::ReflectMatch { .. } => return self.reject_expr("`comptime match`", span, e),
            ExprKind::OnAbort(_, Guard::Canonical(_, s)) => {
                return self.reject_expr("canonical `on_abort` guard", *s, e);
            }
            ExprKind::Destroy { caps, var: x } => {
                self.note_use(x);
                match caps {
                    None => self.ctor("destroy", span),
                    Some(c) => {
                        self.ctor("destroyCaps", span);
                        // The destroyed value's type is not in view: any user glue's parameter
                        // (the prelude's structs are generic, outside the fragment).
                        let glue_free = self.ix.glue_free.clone();
                        let glue = |i: usize| glue_free.get(i).copied().unwrap_or(false);
                        self.key("caps").cap_args(c, glue)?;
                    }
                }
                self.field("x", x);
            }
            ExprKind::Discard(x) | ExprKind::Forget(x) => {
                self.note_use(x);
                let discard = matches!(e.kind, ExprKind::Discard(_));
                self.ctor(if discard { "discard" } else { "forget" }, span);
                self.field("x", x);
            }
            ExprKind::Event(v) | ExprKind::Abort(v) => {
                let event = matches!(e.kind, ExprKind::Event(_));
                self.ctor(if event { "event" } else { "abort" }, span);
                self.key("e").expr(v)?;
            }
            ExprKind::Block(b) => return self.block(b),
            ExprKind::OnAbort(v, Guard::Block(g)) => {
                self.ctor("onAbort", span);
                self.key("e").expr(v)?;
                self.key("guard").block(g)?;
            }
            ExprKind::Binary(op, a, b) => {
                self.ctor("bin", span);
                match binop(*op) {
                    Some(op) => self.field("op", op),
                    None => self.reject("`*%`", span)?,
                }
                self.key("a").expr(a)?;
                self.key("b").expr(b)?;
            }
            ExprKind::Resume(k, v) => {
                self.ctor("resume", span);
                self.field("k", k);
                self.key("e").expr(v)?;
            }
            ExprKind::Cancel(k) => {
                self.ctor("cancel", span);
                self.field("k", k);
            }
            ExprKind::Match {
                mode,
                scrutinee,
                arms,
            } => {
                // Kernel W matches enums only: taking a struct apart (W-Match clause 3) is not
                // transcribed.
                let mut pats = arms.iter().flat_map(|a| &a.pats);
                if let Some(p) = pats.find(|p| self.ix.struct_named(&p.variant).is_some()) {
                    self.reject("`match` taking a struct apart", p.variant_span)?;
                }
                self.ctor("match_", span);
                self.key("borrow");
                match mode {
                    MatchMode::Value => {
                        self.null();
                        self.key("e").expr(scrutinee)?;
                    }
                    MatchMode::Borrow(_) if !scrutinee.is_place() => {
                        self.reject("`match` borrowing a temporary", scrutinee.span)?;
                        self.key("e").expr(scrutinee)?;
                    }
                    MatchMode::Borrow(m) => {
                        self.bool(m.is_mut());
                        self.key("e");
                        self.ctor("read", scrutinee.span);
                        self.key("p").place(scrutinee)?;
                        self.end_ctor();
                    }
                }
                // Kernel W has one variant per arm: an arm with several (all `_`) is written once
                // per variant, so nested ones double the text at each level (`MAX_TEXT`).
                let alts: Vec<(&VariantPat, &Expr)> = (arms.iter())
                    .flat_map(
                        |MatchArm {
                             pats,
                             body,
                             span: _,
                         }| pats.iter().map(move |p| (p, body)),
                    )
                    .collect();
                self.key("pats").list(&alts, |w, (p, _)| {
                    // `V` and `V()` match alike.
                    let VariantPat {
                        variant,
                        variant_span,
                        binders,
                        has_parens: _,
                    } = p;
                    if let Some(e) = w.ix.variant_of(variant) {
                        w.note_name(&e.name);
                    }
                    w.open('{');
                    w.field("variant", variant);
                    w.key("binders").list(binders, |w, (b, bspan)| {
                        if b != "_" {
                            w.binder(b, *bspan)?;
                        }
                        w.open('[');
                        w.str(b);
                        w.line_val(*bspan);
                        w.close(']');
                        Ok(())
                    })?;
                    w.line("line", *variant_span);
                    w.close('}');
                    Ok(())
                })?;
                self.key("bodies")
                    .list(&alts, |w, (_, body)| w.expr(body))?;
            }
        }
        self.end_ctor();
        Ok(())
    }

    /// `gen_new(o, v)`, `gen_get[pa](g)`, `gen_set[pa](g, v)`, `gen_free[pa](o, g)`,
    /// `gen_live(o, g)` (S6 R6, R-GenCheck): the owner operand a place, the `Panic` capability
    /// one name or none (`""`: R-GenCheck, or the generation monitor unchecked).
    fn gen_op(
        &mut self,
        op: crate::syntax::GenOp,
        caps: &[CapArg],
        args: &[Expr],
        span: Span,
    ) -> Res {
        use crate::syntax::GenOp;
        let pa = match caps {
            [] => "",
            [
                CapArg {
                    kind: CapArgKind::Name(pa),
                    span: _,
                },
            ] if matches!(op, GenOp::Get | GenOp::Set | GenOp::Free) => pa.as_str(),
            _ => {
                self.reject(format_args!("`{}` capabilities", op.name()), span)?;
                ""
            }
        };
        self.note_use(pa);
        let owner = |w: &mut Self, o: &Expr| {
            if !o.is_place() {
                w.reject("owner operand other than a place", o.span)?;
                return w.expr(o);
            }
            w.owner_operand(o)?;
            w.key("o").place(o)
        };
        match (op, args) {
            (GenOp::New, [o, v]) => {
                self.ctor("genNew", span);
                owner(self, o)?;
                self.key("e").expr(v)?;
            }
            (GenOp::Get, [g]) => {
                self.ctor("genGet", span);
                self.field("pa", pa);
                self.key("g").expr(g)?;
            }
            (GenOp::Set, [g, v]) => {
                self.ctor("genSet", span);
                self.field("pa", pa);
                self.key("g").expr(g)?;
                self.key("v").expr(v)?;
            }
            (GenOp::Free, [o, g]) => {
                self.ctor("genFree", span);
                self.field("pa", pa);
                owner(self, o)?;
                self.key("g").expr(g)?;
            }
            (GenOp::Live, [o, g]) => {
                self.ctor("genLive", span);
                owner(self, o)?;
                self.key("g").expr(g)?;
            }
            _ => {
                self.reject(format_args!("`{}` arity", op.name()), span)?;
                return self.exprs(args);
            }
        }
        self.end_ctor();
        Ok(())
    }

    /// An owner operand rooted at a parameter borrowing an unbranded tracked or pool owner
    /// (`owner_params`) stays outside.
    fn owner_operand(&self, o: &Expr) -> Res {
        let mut e = o;
        while let ExprKind::Field(b, _) | ExprKind::Deref(b, _) = &e.kind {
            e = b;
        }
        match &e.kind {
            ExprKind::Var(x) if self.owner_params.contains(x) => self.reject(
                "owner operand through a parameter borrowing a tracked or pool owner",
                o.span,
            ),
            _ => Ok(()),
        }
    }
}
