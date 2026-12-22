//! Inline-array sugar (R-Array, surface.md §10): `[T; N]` literals, `a[i]`, `&a[i]`,
//! `&mut a[i]`, `a[i] = x`, `a[i].f = x`, `&a[lo..hi]`, `a.len()`, `a.iter()`, `a.as_slice()`
//! and `for x in &a`, elaborated to the Core W array built-ins and `std::slice`.

use super::BodyLowerer;
use super::arith::compound_op;
use super::types::{Shape, View};
use crate::surface::SRule;
use crate::surface::lower::ity::ITy;
use crate::surface::read::ast;
use crate::syntax::RootEffect;
use crate::syntax::{ArrayOp, Builtin, BytesOp, Expr, ExprKind, IntTy, Len, Mutability, Span};

/// `kind` at `span`.
fn mk(kind: ast::ExprKind, span: Span) -> ast::Expr {
    ast::Expr { kind, span }
}

/// `&e` (`&mut e`).
fn borrow(mutable: bool, e: ast::Expr) -> ast::Expr {
    let span = e.span;
    mk(ast::ExprKind::Borrow(mutable, Box::new(e)), span)
}

/// Whether `e` names a place the checker reads in place: a local, a field of one, a deref.
pub(super) fn is_place(e: &ast::Expr) -> bool {
    match &e.kind {
        ast::ExprKind::Name(_) => true,
        ast::ExprKind::Field(b, _) => is_place(b),
        ast::ExprKind::Unary(ast::UnOp::Deref, b) => is_place(b),
        _ => false,
    }
}

/// The element access `base[i]` a field place `base[i].f…` starts from, if any.
fn elem_root(place: &ast::Expr) -> Option<&ast::Expr> {
    let ast::ExprKind::Field(b, _) = &place.kind else {
        return None;
    };
    match &b.kind {
        ast::ExprKind::Index {
            index: ast::IndexArg::Elem(_),
            ..
        } => Some(b),
        _ => elem_root(b),
    }
}

/// `place` with its element root replaced by `with`.
fn replace_root(place: &ast::Expr, with: &ast::Expr) -> ast::Expr {
    match &place.kind {
        ast::ExprKind::Field(b, f) => {
            let b = match &b.kind {
                ast::ExprKind::Index { .. } => with.clone(),
                _ => replace_root(b, with),
            };
            mk(ast::ExprKind::Field(Box::new(b), f.clone()), place.span)
        }
        _ => place.clone(),
    }
}

impl BodyLowerer<'_> {
    /// The length of an array of shape `view`, as a `usize` expression: the literal or the
    /// `const`.
    pub(super) fn array_len_ast(view: &View, span: Span) -> Option<ast::Expr> {
        match &view.shape {
            Shape::Array {
                len: Len::Lit(n), ..
            } => Some(mk(ast::ExprKind::Int(*n, Some(IntTy::Usize)), span)),
            Shape::Array {
                len: Len::Const(c, _),
                ..
            } => Some(mk(ast::ExprKind::Const(c.to_string()), span)),
            _ => None,
        }
    }

    /// The element type of an array of type `ty`, through at most one borrow.
    pub(super) fn array_elem(&self, ty: &ITy) -> Option<ITy> {
        let inner = match self.infer.shallow_resolve(ty) {
            ITy::Borrow(_, t, _) => self.infer.shallow_resolve(t),
            other => other,
        };
        match inner {
            ITy::Array(_, t) => Some((**t).clone()),
            _ => None,
        }
    }

    /// `f(arr)` where `arr` is the array operand an element built-in takes for `base` of shape
    /// `view`: `&base` (`&mut base`), or a reborrow of a borrowed array. A base that is not a
    /// place (an element of an outer array, a call) is bound to a local first, as the
    /// built-ins take a place's borrow or a local holding one.
    pub(super) fn with_array_arg(
        &mut self,
        base: &ast::Expr,
        view: &View,
        mutable: bool,
        f: impl FnOnce(ast::Expr) -> ast::Expr,
    ) -> ast::Expr {
        if is_place(base) {
            return f(Self::buf_view(base, view.clone(), mutable));
        }
        self.next_b += 1;
        let name = format!("__ab{}", self.next_b);
        let span = base.span;
        let init = match view.borrow {
            Some(_) => base.clone(),
            None => borrow(mutable, base.clone()),
        };
        let stmt = ast::Stmt::Let {
            name: ast::Ident {
                name: name.clone(),
                span,
            },
            ty: None,
            init,
            span,
        };
        let tail = f(Self::name_ast(&name, span));
        mk(
            ast::ExprKind::Block(ast::Block {
                stmts: vec![stmt],
                tail: Some(Box::new(tail)),
                span,
                end: span,
            }),
            span,
        )
    }

    /// An array built-in the sugar elaborates to (a program never names one: S-Name in
    /// `lower_builtin_call`). The element ops take the `Panic` in scope, else their proved
    /// form (R-EntryFact), as the byte built-ins do.
    pub(super) fn lower_array_prim(
        &mut self,
        op: ArrayOp,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        const LEN: &str = "an array repeat `[x; N]` takes a literal or `const` length `N`";
        let usize_ty = ITy::Fixed(IntTy::Usize);
        let mut caps = Vec::new();
        let mut core_args = Vec::new();
        let ret = match op {
            ArrayOp::Repeat => {
                let exp_elem = match expected.map(|t| self.infer.shallow_resolve(t)) {
                    Some(ITy::Array(_, t)) => Some((**t).clone()),
                    _ => None,
                };
                let (x, t) = self.lower_expr(&args[0], exp_elem.as_ref());
                let (n, _) = self.lower_expr(&args[1], Some(&usize_ty));
                let len = match &n.kind {
                    ExprKind::Int(v) => u64::try_from(*v).ok().map(Len::Lit),
                    ExprKind::Const(c, _) => Some(Len::Const(c.as_str().into(), None)),
                    _ => None,
                };
                core_args.extend([x, n]);
                match len {
                    Some(len) => ITy::Array(len, Box::new(t)),
                    None => {
                        self.err(SRule::Type, args[1].span, LEN);
                        ITy::Error
                    }
                }
            }
            ArrayOp::View | ArrayOp::ViewMut => {
                let (a, t) = self.lower_expr(&args[0], None);
                let elem = self.array_elem(&t).unwrap_or(ITy::Error);
                core_args.push(a);
                let view = ITy::Slice(Box::new(elem));
                ITy::Borrow(Mutability::of(op.writes()), Box::new(view), None)
            }
            ArrayOp::Get | ArrayOp::Replace | ArrayOp::Ref | ArrayOp::Mut => {
                let (a, t) = self.lower_expr(&args[0], None);
                let elem = self.array_elem(&t).unwrap_or(ITy::Error);
                core_args.push(a);
                core_args.push(self.lower_expr(&args[1], Some(&usize_ty)).0);
                if op == ArrayOp::Replace {
                    let (x, xt) = self.lower_expr(&args[2], Some(&elem));
                    self.infer.unify(&elem, &xt);
                    core_args.push(x);
                }
                if let Ok(c) = self.resolve_panic_cap_quiet(span) {
                    caps.push(c);
                }
                match op {
                    ArrayOp::Ref => ITy::Borrow(Mutability::Shared, Box::new(elem), None),
                    ArrayOp::Mut => ITy::Borrow(Mutability::Mut, Box::new(elem), None),
                    _ => elem,
                }
            }
        };
        self.unify_expected(expected, &ret);
        let resolved = self.infer.resolve(&ret);
        let call = ExprKind::Call {
            callee: Builtin::Array(op).name().to_string(),
            targs: Vec::new(),
            caps,
            args: core_args,
        };
        let expr = self.mk(call, span, resolved.clone());
        self.per.targs_itys.insert(expr.id, Vec::new());
        (expr, resolved)
    }

    /// `a[i]`: `array_get(&a, i)`, a copy of the element; a non-`copy` element is borrowed
    /// (`&a[i]`), or read a field at a time (`a[i].f`).
    pub(super) fn lower_array_read(
        &mut self,
        base: &ast::Expr,
        view: View,
        idx: &ast::Expr,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        if let Shape::Array {
            copy_elem: false, ..
        } = view.shape
        {
            // Reported here only for an element type no instantiation makes `copy`; any other is
            // Core W's W-Type.
            let elem = self.peek(base, |bl, t| {
                let e = bl.infer.resolve(&bl.array_elem(t)?);
                let never_copy = match &e {
                    ITy::Named(n, ..) => !(bl.env.decls.struct_decl(n).map(|s| s.copy))
                        .or_else(|| bl.env.decls.enum_decl(n).map(|e| e.copy))
                        .unwrap_or(true),
                    ITy::Boxed(..) => true,
                    ITy::Borrow(m, ..) => m.is_mut(),
                    _ => false,
                };
                never_copy.then_some(e)
            });
            if let Some(elem) = elem {
                let msg = format!(
                    "`a[i]` copies the element, and `{elem}` is not `copy`: borrow it (`&a[i]`), or replace it (`replace(&mut a[i], x)`)"
                );
                self.err(SRule::Type, span, msg);
                return self.error_node(span);
            }
        }
        let i = idx.clone();
        let call = self.with_array_arg(base, &view, false, |a| {
            Self::array_ast(ArrayOp::Get, vec![a, i], span)
        });
        self.lower_expr(&call, expected)
    }

    /// `&a[i]`, `&mut a[i]`: `array_ref(&a, i)`, `array_mut(&mut a, i)`. The borrow lends the
    /// whole array (R-Loan).
    pub(super) fn lower_array_borrow(
        &mut self,
        mutable: bool,
        base: &ast::Expr,
        view: View,
        idx: &ast::Expr,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let op = if mutable { ArrayOp::Mut } else { ArrayOp::Ref };
        let i = idx.clone();
        let call = self.with_array_arg(base, &view, mutable, |a| {
            Self::array_ast(op, vec![a, i], span)
        });
        self.lower_expr(&call, expected)
    }

    /// `&a[lo..hi]`, `&mut a[lo..hi]`: `std::slice`'s `range` (`range_mut`) of the array's view
    /// `array_view(&a)` (`array_view_mut(&mut a)`), `_checked` under `Panic`. A missing `lo` is
    /// `0`, a missing `hi` the array's length.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_array_range(
        &mut self,
        mutable: bool,
        base: &ast::Expr,
        view: View,
        lo: Option<&ast::Expr>,
        hi: Option<&ast::Expr>,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let lo = lo.cloned().unwrap_or(mk(ast::ExprKind::Int(0, None), span));
        let Some(hi) = hi.cloned().or_else(|| Self::array_len_ast(&view, span)) else {
            return self.error_node(span);
        };
        let name = match (mutable, self.caps.has(RootEffect::Panic)) {
            (false, false) => "range__std__slice",
            (false, true) => "range_checked__std__slice",
            (true, false) => "range_mut__std__slice",
            (true, true) => "range_mut_checked__std__slice",
        };
        let op = if mutable {
            ArrayOp::ViewMut
        } else {
            ArrayOp::View
        };
        let v = Self::buf_view(base, view, mutable);
        let slice = Self::array_ast(op, vec![v], span);
        self.lower_std_call(name, &[slice, lo, hi], span, expected)
    }

    /// `a[i] = x` and `a[i] op= x`. The element is replaced (`array_replace`) and the old one
    /// bound to a local the implicit drops destroy (surface.md §9). `x` is bound first, and for
    /// `op=` the index next, then the element read `a[i] op x` that is stored, so `a` and `i` are
    /// evaluated once and `a` is not lent while `x` is. A non-`copy`
    /// element's `op=`, or one of an array that is not a place (an element of an outer array),
    /// is written through its borrow `&mut a[i]`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_array_assign(
        &mut self,
        op: ast::AssignOp,
        base: &ast::Expr,
        view: View,
        idx: &ast::Expr,
        value: &ast::Expr,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        self.next_b += 1;
        let k = self.next_b;
        let bind = |name: &str, init: ast::Expr| ast::Stmt::Let {
            name: ast::Ident {
                name: name.to_string(),
                span,
            },
            ty: None,
            init,
            span,
        };
        let copy = matches!(
            view.shape,
            Shape::Array {
                copy_elem: true,
                ..
            }
        );
        // `array_replace` hands back no `&mut` into `a`, so `a[i] = x` and `a[i] op= x` store
        // into storage a `Ref` or `Rc` reaches as an assignment does (W-Type clauses 15, 20).
        let bin = compound_op(op);
        let block = if bin.is_some() && !(copy && is_place(base)) {
            let (bv, bp) = (format!("__bv{k}"), format!("__bp{k}"));
            let elem = mk(
                ast::ExprKind::Index {
                    base: Box::new(base.clone()),
                    index: ast::IndexArg::Elem(Box::new(idx.clone())),
                },
                span,
            );
            let target = mk(
                ast::ExprKind::Unary(ast::UnOp::Deref, Box::new(Self::name_ast(&bp, span))),
                span,
            );
            let store = mk(
                ast::ExprKind::Assign {
                    op,
                    place: Box::new(target),
                    value: Box::new(Self::name_ast(&bv, span)),
                },
                span,
            );
            ast::Block {
                stmts: vec![bind(&bv, value.clone()), bind(&bp, borrow(true, elem))],
                tail: Some(Box::new(store)),
                span,
                end: span,
            }
        } else {
            let mut i = idx.clone();
            let bv = format!("__bv{k}");
            if !copy && let Some(elem) = self.peek(base, |bl, t| bl.view_elem(t)) {
                self.let_types.insert(bv.clone(), elem);
            }
            let mut stmts = vec![bind(&bv, value.clone())];
            let mut x = Self::name_ast(&bv, span);
            if let Some(bin) = bin {
                let (bi, bx) = (format!("__bi{k}"), format!("__bx{k}"));
                stmts.push(ast::Stmt::Let {
                    name: ast::Ident {
                        name: bi.clone(),
                        span,
                    },
                    ty: Some(ast::Ty {
                        kind: ast::TyKind::Fixed(IntTy::Usize),
                        span,
                    }),
                    init: i,
                    span,
                });
                i = Self::name_ast(&bi, span);
                let old = mk(
                    ast::ExprKind::Index {
                        base: Box::new(base.clone()),
                        index: ast::IndexArg::Elem(Box::new(i.clone())),
                    },
                    span,
                );
                let new = mk(ast::ExprKind::Binary(bin, Box::new(old), Box::new(x)), span);
                stmts.push(bind(&bx, new));
                x = Self::name_ast(&bx, span);
            }
            let replace = self.with_array_arg(base, &view, true, |a| {
                Self::array_ast(ArrayOp::Replace, vec![a, i, x], span)
            });
            stmts.push(bind(&format!("__bo{k}"), replace));
            ast::Block {
                stmts,
                tail: None,
                span,
                end: span,
            }
        };
        self.lower_expr(&mk(ast::ExprKind::Block(block), span), expected)
    }

    /// `a[i].f… = x` (`op=`) on an array `a`: `x` is bound first, then the element borrow
    /// `&mut a[i]`, through which the field is written. `None` for any other place. On an array
    /// a `Ref` or `Rc` reaches, where W-Type clause 20 makes no `&mut`, it is `S-Type` here,
    /// naming the store of a whole element that writes it.
    pub(super) fn lower_array_field_assign(
        &mut self,
        op: ast::AssignOp,
        place: &ast::Expr,
        value: &ast::Expr,
        span: Span,
        expected: Option<&ITy>,
    ) -> Option<(Expr, ITy)> {
        let root = elem_root(place)?;
        let ast::ExprKind::Index { base, .. } = &root.kind else {
            return None;
        };
        let copy = match self.view_of(base).shape {
            Shape::Array { copy_elem, .. } => copy_elem,
            _ => return None,
        };
        if self.in_handle_storage(base) {
            let msg = if copy {
                "`a[i].f = x` writes through an `&mut` of the element, and none is made into an array a `Ref` or `Rc` reaches: copy the element out, write it and store it back, `let e = a[i]; e.f = x; a[i] = e`"
            } else {
                "`a[i].f = x` writes through an `&mut` of the element, and none is made into an array a `Ref` or `Rc` reaches: store a whole element, `a[i] = x`"
            };
            self.err(SRule::Type, span, msg);
            return Some(self.error_node(span));
        }
        self.next_b += 1;
        let k = self.next_b;
        let (bv, bp) = (format!("__bv{k}"), format!("__bp{k}"));
        let bind = |name: &str, init: ast::Expr| ast::Stmt::Let {
            name: ast::Ident {
                name: name.to_string(),
                span,
            },
            ty: None,
            init,
            span,
        };
        let deref = mk(
            ast::ExprKind::Unary(ast::UnOp::Deref, Box::new(Self::name_ast(&bp, span))),
            root.span,
        );
        let store = mk(
            ast::ExprKind::Assign {
                op,
                place: Box::new(replace_root(place, &deref)),
                value: Box::new(Self::name_ast(&bv, span)),
            },
            span,
        );
        let block = ast::Block {
            stmts: vec![
                bind(&bv, value.clone()),
                bind(&bp, borrow(true, root.clone())),
            ],
            tail: Some(Box::new(store)),
            span,
            end: span,
        };
        Some(self.lower_expr(&mk(ast::ExprKind::Block(block), span), expected))
    }

    /// Whether array place `base` lies in storage a `Ref` or `Rc` reaches: a step of its path,
    /// `*r` or a field's auto-deref, dereferences one, as the checker's `in_handle_target` reads
    /// it. That reads `*r`'s operand through no borrow or box; reading it through them, as a
    /// field's, differs only at `*b` with `b: &Rc<_>`, which is a handle, never an array: a later
    /// step of the path dereferences it.
    fn in_handle_storage(&mut self, base: &ast::Expr) -> bool {
        let handle = |bl: &mut Self, b: &ast::Expr| {
            bl.peek(b, |bl, t| {
                let mut t = bl.infer.resolve(t);
                loop {
                    match t {
                        ITy::RRef(..) | ITy::Rc(..) => return true,
                        ITy::Borrow(_, i, _) | ITy::Boxed(_, i) => t = *i,
                        _ => return false,
                    }
                }
            })
        };
        match &base.kind {
            ast::ExprKind::Field(b, _) | ast::ExprKind::Unary(ast::UnOp::Deref, b) => {
                handle(self, b) || self.in_handle_storage(b)
            }
            ast::ExprKind::Index { base, .. } => self.in_handle_storage(base),
            _ => false,
        }
    }

    /// A read `v[i].f…` of a field of an element read in place (`lower_elem_in_place`: of an
    /// array, a slice, or a `Buf` of non-`copy` elements) where the element borrow cannot be bound
    /// before the statement (something of it was lowered already): the block
    /// `{ let __bpK = &v[i]; (*__bpK).f… }`, so the field is read in place and the element is
    /// never copied. `None` elsewhere: `lower_field_base` binds the borrow before the statement.
    pub(super) fn lower_elem_field_read(
        &mut self,
        e: &ast::Expr,
        span: Span,
        expected: Option<&ITy>,
    ) -> Option<(Expr, ITy)> {
        let root = elem_root(e)?;
        let ast::ExprKind::Index { base, .. } = &root.kind else {
            return None;
        };
        if self.temps.last().is_some_and(|f| f.start == self.evals)
            || !matches!(
                self.view_of(base).shape,
                Shape::Array { .. } | Shape::Slice | Shape::Buf { copy_elem: false }
            )
        {
            return None;
        }
        self.next_b += 1;
        let bp = format!("__bp{}", self.next_b);
        let deref = mk(
            ast::ExprKind::Unary(ast::UnOp::Deref, Box::new(Self::name_ast(&bp, span))),
            root.span,
        );
        let bind = ast::Stmt::Let {
            name: ast::Ident {
                name: bp.clone(),
                span,
            },
            ty: None,
            init: borrow(false, root.clone()),
            span,
        };
        let block = ast::Block {
            stmts: vec![bind],
            tail: Some(Box::new(replace_root(e, &deref))),
            span,
            end: span,
        };
        Some(self.lower_expr(&mk(ast::ExprKind::Block(block), span), expected))
    }

    /// `&a[i].f…` (`&mut`) on an array or a view `a` where the element borrow cannot be bound
    /// before the statement (something of it was lowered already): the block
    /// `{ let __bpK = &a[i]; &(*__bpK).f… }`, the field borrowed through the element borrow,
    /// as `let l = &a[i]; &l.f` writes it (decision 9445). `None` elsewhere.
    pub(super) fn lower_elem_field_borrow(
        &mut self,
        mutable: bool,
        e: &ast::Expr,
        span: Span,
        expected: Option<&ITy>,
    ) -> Option<(Expr, ITy)> {
        let root = elem_root(e)?;
        let ast::ExprKind::Index { base, .. } = &root.kind else {
            return None;
        };
        let view = self.view_of(base);
        if self.temps.last().is_some_and(|f| f.start == self.evals)
            || !(view.is_view() || matches!(view.shape, Shape::Array { .. }))
        {
            return None;
        }
        self.next_b += 1;
        let bp = format!("__bp{}", self.next_b);
        let deref = mk(
            ast::ExprKind::Unary(ast::UnOp::Deref, Box::new(Self::name_ast(&bp, span))),
            root.span,
        );
        let bind = ast::Stmt::Let {
            name: ast::Ident {
                name: bp.clone(),
                span,
            },
            ty: None,
            init: borrow(mutable, root.clone()),
            span,
        };
        let block = ast::Block {
            stmts: vec![bind],
            tail: Some(Box::new(borrow(mutable, replace_root(e, &deref)))),
            span,
            end: span,
        };
        Some(self.lower_expr(&mk(ast::ExprKind::Block(block), span), expected))
    }

    /// `a.len()`, `a.as_slice()`, `a.as_mut_slice()`, `a.iter()` and `a.iter_mut()` on an array
    /// `recv` (through at most one borrow): its length `N`; its view `array_view(&a)`
    /// (`array_view_mut(&mut a)`); `std::slice::iter` of the view, an `Iterator` over copies of
    /// `copy` elements; `std::slice::iter_mut` of the mutable view, a lending cursor (surface.md
    /// §10 "Iterators"). `s.iter()` and `s.iter_mut()` on a `Slice` borrow are
    /// `std::slice::iter(s)` and `std::slice::iter_mut(s)`; a `Buf`'s are its inherent methods.
    /// `s.copy_from_slice(src)` on a `Slice` borrow or an array is `std::slice::copy_from_slice`
    /// (`_checked` under `Panic`) of its mutable view, on bytes the byte built-in `copy_bytes`.
    /// Any other method is routed by the table of std modules' functions
    /// (`lower_view_fn_method`, route.rs).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_array_method(
        &mut self,
        recv: &ast::Expr,
        mname: &str,
        targs: Option<&[ast::Ty]>,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> Option<(Expr, ITy)> {
        if !super::route::VIEW_METHODS.contains(&mname) {
            return self.lower_view_fn_method(recv, mname, targs, args, span, expected);
        }
        let view = self.view_of(recv);
        if mname == "copy_from_slice" {
            // `s.copy_from_slice(src)` on a `Slice` borrow, an array or a range of either or of a
            // `Buf` (`a[lo..hi]`, borrowed `&mut`): `std::slice`'s, on the mutable view; the
            // proved form requires the lengths' fact, the checked one panics.
            let (ranged, bytes) = match &recv.kind {
                ast::ExprKind::Index {
                    base,
                    index: ast::IndexArg::Range { .. },
                } => {
                    let of = self.view_of(base);
                    (of.is_view() || of.is_array(), of.bytes)
                }
                _ => (false, view.is_bytes()),
            };
            let s = match view.shape {
                _ if ranged => borrow(true, recv.clone()),
                Shape::Slice => Self::buf_view(recv, view, true),
                Shape::Array { .. } => {
                    let v = Self::buf_view(recv, view, true);
                    Self::array_ast(ArrayOp::ViewMut, vec![v], span)
                }
                _ => return None,
            };
            let [src] = args else {
                let msg = "`copy_from_slice` takes the slice to copy from";
                self.err(SRule::Type, span, msg.to_string());
                return Some(self.error_node(span));
            };
            let args = vec![s, src.clone()];
            if bytes {
                let copy = ast::Prim::Builtin(Builtin::Bytes(BytesOp::Copy));
                return Some(self.lower_expr(&Self::prim_ast(copy, args, span), expected));
            }
            let name = if self.caps.has(RootEffect::Panic) {
                "copy_from_slice_checked__std__slice"
            } else {
                "copy_from_slice__std__slice"
            };
            return Some(self.lower_std_call(name, &args, span, expected));
        }
        if mname == "iter_mut" {
            // A `Buf`'s cursor is over its view `&mut v[..]`, whose element loan keeps the facts
            // about `v.len` (an `&mut v` handed to a method would forget them for good).
            let s = match view.shape {
                Shape::Slice => Self::buf_view(recv, view, true),
                Shape::Array { .. } => {
                    let v = Self::buf_view(recv, view, true);
                    Self::array_ast(ArrayOp::ViewMut, vec![v], span)
                }
                Shape::Buf { .. } => {
                    let index = ast::IndexArg::Range { lo: None, hi: None };
                    let all = ast::ExprKind::Index {
                        base: Box::new(recv.clone()),
                        index,
                    };
                    let all = ast::Expr { kind: all, span };
                    borrow(true, all)
                }
                _ => return None,
            };
            if targs.is_some_and(|ts| !ts.is_empty()) || !args.is_empty() {
                self.err(
                    SRule::Type,
                    span,
                    "`iter_mut` takes no arguments".to_string(),
                );
                return Some(self.error_node(span));
            }
            return Some(self.lower_std_call("iter_mut__std__slice", &[s], span, expected));
        }
        if mname == "iter" && view.shape == Shape::Slice {
            if targs.is_some_and(|ts| !ts.is_empty()) || !args.is_empty() {
                self.err(SRule::Type, span, "`iter` takes no arguments".to_string());
                return Some(self.error_node(span));
            }
            let s = Self::buf_view(recv, view, false);
            return Some(self.lower_std_call("iter__std__slice", &[s], span, expected));
        }
        if !matches!(view.shape, Shape::Array { .. }) {
            return None;
        }
        if targs.is_some_and(|ts| !ts.is_empty()) || !args.is_empty() {
            let msg = format!("`{mname}` takes no arguments");
            self.err(SRule::Type, span, msg);
            return Some(self.error_node(span));
        }
        let out = match mname {
            "len" => {
                let len = Self::array_len_ast(&view, span)?;
                self.lower_expr(&len, expected)
            }
            "iter" => {
                let v = Self::buf_view(recv, view, false);
                let slice = Self::array_ast(ArrayOp::View, vec![v], span);
                self.lower_std_call("iter__std__slice", &[slice], span, expected)
            }
            _ => {
                let mutable = mname == "as_mut_slice";
                let op = if mutable {
                    ArrayOp::ViewMut
                } else {
                    ArrayOp::View
                };
                let v = Self::buf_view(recv, view, mutable);
                self.lower_expr(&Self::array_ast(op, vec![v], span), expected)
            }
        };
        Some(out)
    }

    /// `&a` (`&mut a`) of an array where a `&[T]` is expected: the array's view,
    /// `array_view(&a)` (`array_view_mut(&mut a)`), as Rust unsizes `&[T; N]` to `&[T]`.
    pub(super) fn lower_array_unsize(
        &mut self,
        mutable: bool,
        inner: &ast::Expr,
        span: Span,
        expected: Option<&ITy>,
    ) -> Option<(Expr, ITy)> {
        let Some(ITy::Borrow(_, want, _)) = expected.map(|t| self.infer.shallow_resolve(t)) else {
            return None;
        };
        let ITy::Slice(elem) = self.infer.shallow_resolve(want).clone() else {
            return None;
        };
        // `&[]` at an `&[T]` is `&[z; 0]` viewed, `z` the literal `[]` at a `[T; 0]` repeats.
        if let ast::ExprKind::ArrayList(es) = &inner.kind
            && es.is_empty()
        {
            let elem = self.infer.resolve(&elem);
            let Some(z) = Self::empty_elem(&elem, inner.span) else {
                // An element type a later argument would settle has no name to show yet.
                let of = match self.infer.has_unsolved(&elem) {
                    true => "an element type not known here".to_string(),
                    false => format!("`{elem}`"),
                };
                let msg = format!(
                    "`&[]` views an empty array of integers, floats, `Bool`s, `char`s, `Str`s or tuples or arrays of them, and this one is of {of}: pass an empty view of a slice of it, `&xs[..0]`"
                );
                self.err(SRule::Type, span, msg);
                return Some(self.error_node(span));
            };
            let len = Box::new(mk(ast::ExprKind::Int(0, None), inner.span));
            let elem = Box::new(z);
            let rep = mk(ast::ExprKind::ArrayRepeat { elem, len }, inner.span);
            return self.lower_array_unsize(mutable, &rep, span, expected);
        }
        let view = self.view_of(inner);
        if view.borrow.is_some() || !matches!(view.shape, Shape::Array { .. }) {
            return None;
        }
        let op = if mutable {
            ArrayOp::ViewMut
        } else {
            ArrayOp::View
        };
        let call = Self::array_ast(op, vec![borrow(mutable, inner.clone())], span);
        Some(self.lower_expr(&call, expected))
    }

    /// `[a, b, …]` at an array type: the Core W literal, its elements of one type, evaluated
    /// in order. `[]` reads the expected type only: at a `[T; 0]` it is `array_repeat(z, 0)`,
    /// `z` a literal of `T` (`empty_elem`), which makes no element and performs nothing.
    pub(super) fn lower_core_array_list(
        &mut self,
        elems: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        if elems.is_empty() {
            let want = expected.map(|t| self.infer.resolve(t));
            let msg = match &want {
                Some(ITy::Array(n, t)) if n.value() == Some(0) => match Self::empty_elem(t, span) {
                    Some(z) => {
                        let n = mk(ast::ExprKind::Int(0, None), span);
                        let call = Self::array_ast(ArrayOp::Repeat, vec![z, n], span);
                        return self.lower_expr(&call, expected);
                    }
                    None => format!(
                        "`[]` makes an empty array of integers, floats, `Bool`s, `char`s, `Str`s or \
                         arrays or tuples of them, and `{t}` is none: for a `copy` element type write \
                         `[x; 0]` with any `x` of it; there is no empty array of a type that is \
                         not `copy`"
                    ),
                },
                Some(ITy::Array(..)) => format!(
                    "`[]` is an empty array, and a `{}` is expected",
                    want.as_ref().expect("an array")
                ),
                _ => "an array literal has at least one element: `[x; 0]` makes an empty array"
                    .to_string(),
            };
            self.err(SRule::Type, span, msg);
            return self.error_node(span);
        }
        let elem = match expected.map(|t| self.infer.shallow_resolve(t)) {
            Some(ITy::Array(_, t)) => (**t).clone(),
            _ => self.infer.fresh_var(span, false),
        };
        let mut es = Vec::with_capacity(elems.len());
        for e in elems {
            let (x, t) = self.lower_expr(e, Some(&elem));
            self.infer.unify(&elem, &t);
            es.push(x);
        }
        let ty = ITy::Array(Len::Lit(elems.len() as u64), Box::new(elem));
        self.unify_expected(expected, &ty);
        let ty = self.infer.resolve(&ty);
        self.typed(ExprKind::ArrayLit(es), span, ty)
    }

    /// A literal of `ty` for `[]`'s `array_repeat(z, 0)`, which copies it no time: `0` of an
    /// integer type, `0.0` of a float, `false`, `'\0'`, `""`, and `[z; m]` of an array of those.
    fn empty_elem(ty: &ITy, span: Span) -> Option<ast::Expr> {
        let kind = match ty {
            ITy::Int => ast::ExprKind::Int(0, None),
            ITy::Fixed(it) => ast::ExprKind::Int(0, Some(*it)),
            ITy::Float(ft) => ast::ExprKind::Float("0.0".into(), Some(*ft)),
            ITy::Bool => ast::ExprKind::Bool(false),
            ITy::Char => ast::ExprKind::Char('\0'),
            ITy::Str => ast::ExprKind::Str(String::new()),
            ITy::Array(Len::Lit(m), t) => {
                let n = mk(ast::ExprKind::Int(*m, None), span);
                return Some(Self::array_ast(
                    ArrayOp::Repeat,
                    vec![Self::empty_elem(t, span)?, n],
                    span,
                ));
            }
            ITy::Named(n, _, ts) if crate::surface::lower::ty::TUPLES.contains(&n.as_str()) => {
                let zs = ts.iter().map(|t| Self::empty_elem(t, span));
                ast::ExprKind::Tuple(zs.collect::<Option<_>>()?)
            }
            _ => return None,
        };
        Some(mk(kind, span))
    }
}
