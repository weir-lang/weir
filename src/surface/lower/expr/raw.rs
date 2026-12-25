//! Calls of the raw built-ins (systems.md §3, syntax.md "Built-ins"; decision 2300): each
//! spelled as in Core W, its operands typed and the `Alloc` or `Free` capability it performs
//! through resolved by §7 for the region its pointer names. Whether one may be written where it
//! is (R-UnsafeScope) is the checker's; whether its module may hold `unsafe` at all is S-Unsafe.

use super::BodyLowerer;
use super::resolve::ALLOC;
use crate::surface::lower::caps::CapEffect;
use crate::surface::lower::ity::{IRegion, ITy};
use crate::surface::read::ast;
use crate::surface::{SRule, SurfaceError};
use crate::syntax::RootEffect;
use crate::syntax::{CapArg, Expr, ExprKind, IntTy, Mutability, RawOp, Span};

const USIZE: ITy = ITy::Fixed(IntTy::Usize);

/// The prelude's `Layout`, the request an allocator is handed.
fn layout_ty() -> ITy {
    ITy::Named(crate::check::LAYOUT.into(), None, Vec::new())
}

/// What a raw built-in's call needs from `lower_builtin_call`: its written type arguments and
/// capabilities, and where its Core W type arguments, capabilities and operands go.
pub(super) struct RawCall<'c> {
    pub targs: Option<&'c [(ITy, Span)]>,
    pub caps: Option<&'c [CapArg]>,
    pub core_targs: &'c mut Vec<(ITy, Span)>,
    pub core_caps: &'c mut Vec<CapArg>,
    pub core_args: &'c mut Vec<Expr>,
}

impl BodyLowerer<'_> {
    /// The symbol of the C function `f` names, if it names one.
    fn c_symbol(&mut self, f: &ast::Expr) -> Option<String> {
        let core = match &f.kind {
            ast::ExprKind::Name(id) => self.env.lookup_in_file(id.span.file, id)?,
            ast::ExprKind::Path(path) => self.resolve_item_path(path)?.name,
            _ => return None,
        };
        let decls = &self.env.decls;
        if decls.has_fn(&core) {
            return decls.fn_sig(&core)?.export.clone();
        }
        Some(decls.extern_decl(&core)?.symbol()?.to_string())
    }
    /// The raw built-in `op` applied to `args`: its result type.
    pub(super) fn lower_raw_call(
        &mut self,
        op: RawOp,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
        call: RawCall<'_>,
    ) -> ITy {
        let RawCall {
            targs,
            caps,
            core_targs,
            core_caps,
            core_args,
        } = call;
        let written = targs.and_then(|ts| ts.first()).map(|(t, _)| t.clone());
        // The pointer operand first, then the rest with the types their slots need.
        let mut ptr = None;
        let mut rest = args;
        if op.takes_pointer()
            && let Some((a0, tail)) = args.split_first()
        {
            let (e, t) = self.lower_expr(a0, pointer_expectation(op, expected));
            core_args.push(e);
            ptr = self.ptr_parts(&t);
            rest = tail;
        }
        let elem = || ptr.as_ref().map_or(ITy::Error, |(_, t)| t.clone());
        let region =
            |s: &Self| (ptr.as_ref()).map_or_else(|| s.ambient(), |(r, _)| s.region_name(r));
        let mut operands = |s: &mut Self, want: &[Option<ITy>]| {
            for (i, a) in rest.iter().enumerate() {
                let w = want.get(i).cloned().flatten();
                let (e, t) = s.lower_expr(a, w.as_ref());
                if let Some(w) = &w {
                    s.infer.unify(w, &t);
                }
                core_args.push(e);
            }
        };
        match op {
            RawOp::AllocRaw => {
                let (exp_reg, exp_elem) = match expected.map(|t| self.infer.shallow_resolve(t)) {
                    Some(ITy::Ptr(r, t)) => (Some(self.region_name(r)), Some((**t).clone())),
                    _ => (None, None),
                };
                let elem = written
                    .or(exp_elem)
                    .unwrap_or_else(|| self.infer.fresh_var(span, true));
                if targs.is_none() {
                    *core_targs = vec![(elem.clone(), span)];
                }
                let region = match caps {
                    Some(cs) => cs.first().map(|c| self.alloc_cap_region(c)),
                    None => self
                        .resolve_alloc_cap(exp_reg.as_deref(), span)
                        .map(|(c, r)| {
                            core_caps.push(c);
                            r
                        }),
                };
                // `n`, then the alignment if written (W-Align clause 5).
                operands(self, &[Some(USIZE), Some(USIZE)]);
                let region = region.unwrap_or_else(|| self.ambient());
                ITy::Ptr(IRegion::Named(region), Box::new(elem))
            }
            RawOp::PtrOffset | RawOp::PtrTag => {
                operands(self, &[Some(USIZE)]);
                ptr_ty(&ptr)
            }
            RawOp::PtrRead => elem(),
            RawOp::PtrWrite => {
                operands(self, &[Some(elem())]);
                ITy::Unit
            }
            RawOp::PtrRef | RawOp::PtrMut => {
                let m = Mutability::of(op == RawOp::PtrMut);
                ITy::Borrow(m, Box::new(elem()), None)
            }
            RawOp::PtrCopy | RawOp::PtrMove => {
                operands(self, &[Some(ptr_ty(&ptr)), Some(USIZE)]);
                ITy::Unit
            }
            RawOp::FreeRaw => {
                if caps.is_none() {
                    let r = region(self);
                    core_caps.extend(self.resolve_region_cap(op, &r, false, span));
                }
                operands(self, &[Some(USIZE)]);
                ITy::Unit
            }
            // Its glue's capabilities resolve as a `destroy`'s do, lexically in Core W.
            RawOp::DestroyRaw => ITy::Unit,
            RawOp::ResizeRaw | RawOp::ReallocRaw => {
                if caps.is_none() {
                    let r = region(self);
                    core_caps.extend(self.resolve_region_cap(op, &r, true, span));
                }
                operands(self, &[Some(USIZE), Some(USIZE), Some(USIZE)]);
                match op {
                    RawOp::ReallocRaw => ptr_ty(&ptr),
                    _ => ITy::Bool,
                }
            }
            // A view names no region: where its slots live is its origins' (R-UnsafeScope).
            RawOp::PtrSlice | RawOp::PtrSliceMut => {
                operands(self, &[Some(USIZE)]);
                let m = Mutability::of(op == RawOp::PtrSliceMut);
                ITy::Borrow(m, Box::new(ITy::Slice(Box::new(elem()))), None)
            }
            // The pointer's region is the one its position expects, else the ambient one, as
            // for a region only a result names (decision 10800).
            RawOp::SlicePtr => {
                let Some(a0) = args.first() else {
                    return ITy::Error;
                };
                let (e, t) = self.lower_expr(a0, None);
                core_args.push(e);
                let mut t = self.infer.shallow_resolve(&t).clone();
                while let ITy::Borrow(_, inner, _) = t {
                    t = self.infer.shallow_resolve(&inner).clone();
                }
                let exp_reg = match expected.map(|t| self.infer.shallow_resolve(t)) {
                    Some(ITy::Ptr(r, _)) => Some(r.clone()),
                    _ => None,
                };
                match t {
                    ITy::Slice(elem) => ITy::Ptr(
                        exp_reg.unwrap_or_else(|| IRegion::Named(self.ambient())),
                        elem,
                    ),
                    _ => ITy::Error,
                }
            }
            // A buffer's bytes as storage of the allocator whose clause this is; the checker
            // gives the pointer that allocator's region.
            RawOp::BytesStorage => {
                for a in args {
                    core_args.push(self.lower_expr(a, None).0);
                }
                ITy::Ptr(
                    IRegion::Named(self.ambient()),
                    Box::new(ITy::Fixed(IntTy::U8)),
                )
            }
            RawOp::PtrAlignOffset => {
                operands(self, &[Some(USIZE)]);
                USIZE
            }
            RawOp::PtrTagOf | RawOp::PtrAddr => USIZE,
            RawOp::FnAddr => {
                if let Some(f) = args.first() {
                    let sym = self.c_symbol(f);
                    if sym.is_none() {
                        let msg = "`fn_addr` takes the name of a C function: an extern that links a symbol, or an `export \"C\" fn`";
                        self.err(SRule::Type, f.span, msg);
                    }
                    let name = ExprKind::Str(sym.unwrap_or_default());
                    core_args.push(self.mk(name, f.span, ITy::Str));
                }
                let r = IRegion::Named(crate::syntax::FOREIGN_REGION.into());
                ITy::Ptr(r, Box::new(ITy::Fixed(IntTy::U8)))
            }
            RawOp::PtrCast => {
                let exp_elem = match expected.map(|t| self.infer.shallow_resolve(t)) {
                    Some(ITy::Ptr(_, t)) => Some((**t).clone()),
                    _ => None,
                };
                let elem = written
                    .or(exp_elem)
                    .unwrap_or_else(|| self.infer.fresh_var(span, true));
                if targs.is_none() {
                    *core_targs = vec![(elem.clone(), span)];
                }
                let r = IRegion::Named(crate::syntax::FOREIGN_REGION.into());
                ITy::Ptr(r, Box::new(elem))
            }
            RawOp::PtrIsNull => ITy::Bool,
            RawOp::PtrNull => {
                let (exp_reg, exp_elem) = match expected.map(|t| self.infer.shallow_resolve(t)) {
                    Some(ITy::Ptr(r, t)) => (Some(r.clone()), Some((**t).clone())),
                    _ => (None, None),
                };
                let elem = written
                    .or(exp_elem)
                    .unwrap_or_else(|| self.infer.fresh_var(span, true));
                if targs.is_none() {
                    *core_targs = vec![(elem.clone(), span)];
                }
                operands(self, &[]);
                let r = exp_reg.unwrap_or_else(|| IRegion::Named(self.ambient()));
                ITy::Ptr(r, Box::new(elem))
            }
            RawOp::PtrFromAddr => {
                let exp_elem = match expected.map(|t| self.infer.shallow_resolve(t)) {
                    Some(ITy::Ptr(_, t)) => Some((**t).clone()),
                    _ => None,
                };
                let elem = written
                    .or(exp_elem)
                    .unwrap_or_else(|| self.infer.fresh_var(span, true));
                if targs.is_none() {
                    *core_targs = vec![(elem.clone(), span)];
                }
                operands(self, &[Some(USIZE)]);
                let r = IRegion::Named(crate::syntax::FOREIGN_REGION.into());
                ITy::Ptr(r, Box::new(elem))
            }
            RawOp::MemPtr | RawOp::MemIntoPtr => {
                let Some(a0) = args.first() else {
                    return ITy::Error;
                };
                let (e, t) = self.lower_expr(a0, None);
                core_args.push(e);
                let mut t = self.infer.shallow_resolve(&t).clone();
                while let ITy::Borrow(_, inner, _) = t {
                    t = self.infer.shallow_resolve(&inner).clone();
                }
                let r = match t {
                    ITy::Mem(r) => r,
                    _ => IRegion::Named(self.ambient()),
                };
                ITy::Ptr(r, Box::new(ITy::Fixed(IntTy::U8)))
            }
            RawOp::MemFromPtr => {
                operands(self, &[Some(USIZE)]);
                let r = ptr
                    .as_ref()
                    .map_or(IRegion::Named(self.ambient()), |(r, _)| r.clone());
                ITy::Mem(r)
            }
            RawOp::LayoutOf | RawOp::LayoutArray => {
                let elem = written.unwrap_or_else(|| self.infer.fresh_var(span, true));
                if targs.is_none() {
                    *core_targs = vec![(elem, span)];
                }
                operands(self, &[Some(USIZE)]);
                layout_ty()
            }
            RawOp::SizeOf | RawOp::AlignOf => {
                let t = written.unwrap_or_else(|| self.infer.fresh_var(span, true));
                if targs.is_none() {
                    *core_targs = vec![(t, span)];
                }
                operands(self, &[]);
                USIZE
            }
            RawOp::CharFromU32Unchecked => {
                operands(self, &[Some(ITy::Fixed(IntTy::U32))]);
                ITy::Char
            }
            RawOp::LayoutNew => {
                operands(self, &[Some(USIZE), Some(USIZE)]);
                layout_ty()
            }
        }
    }

    /// The region and pointee of a raw pointer type, when `t` is one.
    fn ptr_parts(&self, t: &ITy) -> Option<(IRegion, ITy)> {
        match self.infer.shallow_resolve(t) {
            ITy::Ptr(r, inner) => Some((r.clone(), (**inner).clone())),
            _ => None,
        }
    }

    fn ambient(&self) -> String {
        self.caps.ambient_region().to_string()
    }

    /// A region's name; one inference has not fixed is the ambient region's.
    fn region_name(&self, r: &IRegion) -> String {
        match r {
            IRegion::Named(n) => n.clone(),
            IRegion::Var(_) => self.ambient(),
        }
    }

    /// The capability a raw built-in performs through, written without `[c]`: the innermost
    /// `Alloc` serving `region` in scope, or for a `free`, an `Alloc` or a `Free` serving it
    /// (§7); `S-Cap` when there is none.
    fn resolve_region_cap(
        &mut self,
        op: RawOp,
        region: &str,
        alloc: bool,
        span: Span,
    ) -> Option<CapArg> {
        let free = CapEffect::Root(RootEffect::Free);
        let found = (self.caps.iter_live()).find(|c| {
            (c.effect == ALLOC || (!alloc && c.effect == free))
                && c.region.as_deref() == Some(region)
        });
        if let Some(c) = found {
            return Some(CapArg {
                kind: c.arg_kind.clone(),
                span,
            });
        }
        let effect = if alloc {
            RootEffect::Alloc
        } else {
            RootEffect::Free
        };
        let msg = format!(
            "`{}` needs an `{}` capability serving region `{region}`, and none is in scope",
            op.name(),
            effect.name()
        );
        let err = SurfaceError::new(SRule::Cap, span, msg);
        self.push_missing(err, effect.name(), None, &[], Some(region));
        None
    }
}

/// What `op`'s pointer operand is expected to be: a `realloc_raw`, `ptr_offset` or `ptr_tag`
/// returns its operand's type, so the call's expected type is the operand's.
fn pointer_expectation(op: RawOp, expected: Option<&ITy>) -> Option<&ITy> {
    match op {
        RawOp::PtrOffset | RawOp::PtrTag | RawOp::ReallocRaw => {
            expected.filter(|t| matches!(t, ITy::Ptr(..)))
        }
        _ => None,
    }
}

/// The type of the pointer operand, `Error` when it is no pointer.
fn ptr_ty(ptr: &Option<(IRegion, ITy)>) -> ITy {
    ptr.as_ref().map_or(ITy::Error, |(r, t)| {
        ITy::Ptr(r.clone(), Box::new(t.clone()))
    })
}
