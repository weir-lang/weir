//! Types: each `Ty` as the model's `KW.Ty`, and a type parameter as the `KW.TParam` written
//! again at every use; a type outside the fragment is refused where it is written.

use super::{Res, TyAt, W, names_storage, user};
use crate::syntax::{Count, Kind, RegionClass, Span, Ty, TypeBoundDecl, TypeParam};

impl<'p> W<'p> {
    /// One `KW.TParam`, as `tparams` admits it; written again at every `Ty.param`.
    pub(super) fn tparam(&mut self, tp: &TypeParam) {
        // `fix`, `owned`, `reflect`, `canon` and `default` are gated in `tparams`, which also
        // skips `sort`.
        let TypeParam {
            name,
            bound,
            default: _,
            span,
        } = tp;
        let TypeBoundDecl {
            sort: _,
            destr,
            copy,
            portable,
            fix: _,
            owned: _,
            drops,
            reflect: _,
            canon: _,
            span: _,
            kept: _,
        } = bound;
        self.open('{');
        self.field("name", name);
        self.key("destr");
        match destr {
            Some(d) => self.str(d.name()),
            None => self.null(),
        }
        self.key("copy").bool(*copy);
        self.key("portable").bool(*portable);
        self.key("drops");
        match drops {
            Some(cs) => {
                self.open('[');
                for (c, _) in cs {
                    self.str(c);
                }
                self.close(']');
            }
            None => self.null(),
        }
        self.line("line", *span);
        self.close('}');
    }

    /// `Cont[t, k]` or `Queue[t, k]`, as constructor `ctor`.
    fn cont_ty(&mut self, ctor: &str, t: &Ty, k: Kind, span: Span) -> Res {
        self.wrap(ctor);
        self.key("t").ty(t, span)?;
        self.key("k").kind(k);
        self.end_ctor();
        Ok(())
    }

    /// A release list `ts` as `KW.Ty`'s `nil`/`cons` (S6 R6): each entry a type by value.
    fn release_list(&mut self, ts: &[Ty], span: Span) -> Res {
        match ts.split_first() {
            None => self.str("nil"),
            Some((t, rest)) => {
                self.wrap("cons");
                self.key("hd").ty(t, span)?;
                self.key("tl").release_list(rest, span)?;
                self.end_ctor();
            }
        }
        Ok(())
    }

    /// `ty` written at `at` (`TyAt`).
    pub(super) fn ty_at(&mut self, at: TyAt, ty: &Ty, span: Span) -> Res {
        let outer = std::mem::replace(&mut self.ty_at, at);
        let r = self.ty(ty, span);
        self.ty_at = outer;
        r
    }

    /// `span` locates the written type, for the reason when it is outside the fragment.
    pub(super) fn ty(&mut self, ty: &Ty, span: Span) -> Res {
        match ty {
            Ty::Boxed(r, _) | Ty::RRef(r, _) => self.regions_written.push(r.clone()),
            Ty::Named(_, Some(r), _) => self.regions_written.push(r.to_string()),
            _ => {}
        }
        match ty {
            Ty::Unit => self.str("unit"),
            Ty::Int => self.str("int"),
            Ty::Bool => self.str("bool"),
            Ty::Str => self.str("str"),
            Ty::Never => self.str("never"),
            Ty::Named(n, None, args) if args.is_empty() => {
                self.note_name(n);
                match self.ix.enum_named(n) {
                    Some(e) if !user(e.span) => {
                        return self.reject(format_args!("prelude enum `{}`", n.as_str()), span);
                    }
                    Some(_) => self.wrap("enum"),
                    // The prelude's `Layout` (S6 R7): a request, abstracted to its identity.
                    None if n == "Layout" && self.allocators => {
                        self.str("layout");
                        return Ok(());
                    }
                    None if self.ix.structs(n).iter().any(|s| !user(s.span)) => {
                        return self.reject(format_args!("prelude struct `{}`", n.as_str()), span);
                    }
                    None => self.wrap("struct"),
                }
                self.field("name", n);
                self.end_ctor();
            }
            Ty::Param(n) if self.tparams.iter().any(|tp| &tp.name == n) => {
                let tps = self.tparams;
                let tp = tps
                    .iter()
                    .find(|tp| &tp.name == n)
                    .expect("a declared parameter");
                self.wrap("param");
                self.key("tp").tparam(tp);
                self.end_ctor();
            }
            Ty::Named(_, None, _) | Ty::Param(_) => {
                if let Ty::Named(n, ..) = ty {
                    self.note_name(n);
                }
                return self.reject_ty("type parameter or generic type", ty, span);
            }
            // A homed struct or enum `N[r]` (S6 R6, R-Home clause 1); a generic one has type
            // arguments, outside.
            Ty::Named(n, Some(r), args) if args.is_empty() => {
                self.note_name(n);
                match self.ix.enum_named(n) {
                    Some(e) if !user(e.span) => {
                        return self.reject(format_args!("prelude enum `{}`", n.as_str()), span);
                    }
                    Some(_) => self.wrap("henum"),
                    None if self.ix.structs(n).iter().any(|s| !user(s.span)) => {
                        return self.reject(format_args!("prelude struct `{}`", n.as_str()), span);
                    }
                    None => self.wrap("hstruct"),
                }
                self.field("name", n);
                self.field("r", r);
                self.end_ctor();
            }
            Ty::Named(n, Some(_), _) => {
                self.note_name(n);
                return self.reject_ty("type argument", ty, span);
            }
            // `resize`'s `&mut Mem[_]` is the one borrow of a block or request (S6 R7).
            Ty::Borrow(m, t, None)
                if names_storage(t)
                    && !(m.is_mut() && self.resize_param && matches!(**t, Ty::Mem(_))) =>
            {
                return self.reject("borrow of `Mem` or `Layout` outside `resize`", span);
            }
            Ty::Borrow(m, t, None) => {
                self.wrap(if m.is_mut() { "refMut" } else { "ref" });
                self.key("t").ty(t, span)?;
                self.end_ctor();
            }
            Ty::Borrow(_, _, Some(_)) => {
                return self.reject_ty("declared origin `&{…}`", ty, span);
            }
            Ty::Cont(t, k) => self.cont_ty("cont", t, *k, span)?,
            Ty::Queue(t, k) => self.cont_ty("queue", t, *k, span)?,
            // Heap boxes (S6 R4): the ambient region `_`, and `heap` itself in `main`, where `_`
            // is the heap. Any other region a type names (an owner's, a region parameter, `home`,
            // `heap` outside `main`, or none: W-Name) is resolved by `KW.check` where the type is
            // written (S6 R5, R6).
            Ty::Boxed(r, t) if r == "_" || (r == crate::prelude::HEAP && self.in_main) => {
                self.wrap("box");
                self.key("t").ty(t, span)?;
                self.end_ctor();
            }
            Ty::Boxed(r, _) | Ty::RRef(r, _) | Ty::Gen(r, _) if self.owner_params.contains(r) => {
                return self.reject_ty(
                    "region named by a parameter borrowing a tracked or pool owner",
                    ty,
                    span,
                );
            }
            Ty::Boxed(r, t) => {
                self.wrap("rbox");
                self.field("r", r);
                self.key("t").ty(t, span)?;
                self.end_ctor();
            }
            Ty::RRef(r, t) => {
                self.wrap("rref");
                self.field("r", r);
                self.key("t").ty(t, span)?;
                self.end_ctor();
            }
            Ty::Ptr(..) => return self.reject_ty("`Ptr` type", ty, span),
            Ty::Slice(..) => return self.reject_ty("`Slice` type", ty, span),
            // S6 R6: a handle into a pool region named by a binder or `_`; `home` and `heap` are
            // R6b's.
            Ty::Gen(r, _) if r == "home" || r == crate::prelude::HEAP => {
                return self.reject_ty(format_args!("`Gen[{r}]`"), ty, span);
            }
            Ty::Gen(r, t) => {
                self.wrap("gen");
                self.field("r", r);
                self.key("t").ty(t, span)?;
                self.end_ctor();
            }
            Ty::Rc(Count::Plain, ..) => return self.reject_ty("`Rc` type", ty, span),
            Ty::Rc(Count::Atomic, ..) => return self.reject_ty("`Arc` type", ty, span),
            // S6 R5/R6c: an arena owner, in any position (a `let` annotation, a parameter, a
            // result, a field, a payload, an op's or clause's parameter).
            Ty::Owner(RegionClass::Arena, brand, _) => {
                self.wrap("owner");
                self.key("brand");
                match brand {
                    Some(b) => self.str(b),
                    None => self.null(),
                }
                self.end_ctor();
            }
            // S6 R6: tracked and pool owners in every position, their release lists written as a
            // `nil`/`cons` list of types (Syntax.lean `Ty.tracked`).
            Ty::Owner(class, brand, ts) => {
                self.wrap(if *class == RegionClass::Tracked {
                    "tracked"
                } else {
                    "pool"
                });
                self.key("brand");
                match brand {
                    Some(b) => self.str(b),
                    None => self.null(),
                }
                self.key("stores").release_list(ts, span)?;
                self.end_ctor();
            }
            Ty::Fn(..) => return self.reject_ty("`fn` type", ty, span),
            Ty::Dyn(..) => return self.reject_ty("`dyn` type", ty, span),
            Ty::Waker => return self.reject("`Waker` type", span),
            Ty::Fd => return self.reject("`Fd` type", span),
            Ty::Group => return self.reject("`Group` type", span),
            // A block of the code unit's ambient region (S6 R7); one named otherwise is an owner's
            // or a region parameter's.
            Ty::Mem(r) if r == "_" && self.allocators => {
                self.wrap("mem");
                self.field("r", r);
                self.end_ctor();
            }
            Ty::Mem(_) => return self.reject("`Mem` type", span),
            Ty::Atomic(_) => return self.reject_ty("`Atomic` type", ty, span),
            Ty::Mutex(_) => return self.reject_ty("`Mutex` type", ty, span),
            Ty::Slots(..) => return self.reject_ty("`Slots` type", ty, span),
            Ty::Fixed(it) => return self.reject(format_args!("`{it}` type"), span),
            Ty::Float(ft) => return self.reject(format_args!("`{ft}` type"), span),
            Ty::Char => return self.reject("`char` type", span),
            Ty::Simd(..) => return self.reject_ty("`Simd` type", ty, span),
            Ty::Mask(..) => return self.reject_ty("`Mask` type", ty, span),
            Ty::Bytes(_) => return self.reject("`Bytes` type", span),
            Ty::Array(..) => return self.reject_ty("inline array type", ty, span),
            Ty::Error | Ty::NewQueue | Ty::NewSlots | Ty::Answer(_) => {
                return self.reject("checker-internal type", span);
            }
        }
        Ok(())
    }
}
