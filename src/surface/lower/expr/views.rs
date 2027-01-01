//! Byte and buffer sugar (surface.md §10, decision 389 B3): indexing, ranges, element borrows
//! and methods on `Str`, `Buf<T>` and `&[T]`, whose `u8` elements (`&[u8]`, `[u8; N]`) are
//! read, written and ranged by the byte built-ins; an inline array's other forms (`[T; N]`)
//! are in `array.rs`.

use super::BodyLowerer;
use super::arith::compound_op;
use super::array::is_place;
use super::types::{Shape, View};
use crate::surface::SRule;
use crate::surface::lower::ity::ITy;
use crate::surface::read::ast;
use crate::syntax::RootEffect;
use crate::syntax::{Builtin, BytesOp, ConvertOp, Expr, ExprKind, IntTy, Len, Span};

/// An element or range operation on a `Buf<T>` or `&[T]` view.
#[derive(Clone, Copy)]
enum ViewOp {
    /// `&v[i]`, `&mut v[i]`.
    Borrow,
    /// `&v[lo..hi]`, `&mut v[lo..hi]`.
    Range,
    /// `v[i]`.
    Get,
    /// `v[i] = x`.
    Replace,
}

/// Whether `e` is a literal, or a path of names, fields, derefs and elements at an index that is
/// one: it runs no code of the program's.
fn path(e: &ast::Expr) -> bool {
    match &e.kind {
        ast::ExprKind::Name(_) | ast::ExprKind::Int(..) | ast::ExprKind::ByteStr(_) => true,
        ast::ExprKind::Field(b, _)
        | ast::ExprKind::Unary(ast::UnOp::Deref, b)
        | ast::ExprKind::AsIndex(b) => path(b),
        ast::ExprKind::Index {
            base,
            index: ast::IndexArg::Elem(i),
        } => path(base) && path(i),
        _ => false,
    }
}

/// Whether a range without an end, or a compound assignment, may read place `e` twice. An
/// element itself is no such base: it is read by value, and `&v[i]` is what a range views.
pub(super) fn read_again(e: &ast::Expr) -> bool {
    path(e) && !matches!(e.kind, ast::ExprKind::Index { .. })
}

/// The std function `op` calls on a buffer (`slice`: a slice view), `mutable`, `checked` under
/// `Panic`: a method of `std::buf`'s `Buf`, or a function of `std::slice`.
fn view_fn(op: ViewOp, slice: bool, mutable: bool, checked: bool) -> &'static str {
    let [plain, checked_form] = match (op, slice, mutable) {
        (ViewOp::Borrow, false, false) => [
            "Buf__std__buf__index_ref",
            "Buf__std__buf__index_ref_checked",
        ],
        (ViewOp::Borrow, false, true) => [
            "Buf__std__buf__index_mut",
            "Buf__std__buf__index_mut_checked",
        ],
        (ViewOp::Borrow, true, false) => ["index_ref__std__slice", "index_ref_checked__std__slice"],
        (ViewOp::Borrow, true, true) => ["index_mut__std__slice", "index_mut_checked__std__slice"],
        (ViewOp::Range, false, false) => ["Buf__std__buf__slice", "Buf__std__buf__slice_checked"],
        (ViewOp::Range, false, true) => [
            "Buf__std__buf__slice_mut",
            "Buf__std__buf__slice_mut_checked",
        ],
        (ViewOp::Range, true, false) => ["range__std__slice", "range_checked__std__slice"],
        (ViewOp::Range, true, true) => ["range_mut__std__slice", "range_mut_checked__std__slice"],
        (ViewOp::Get, false, _) => ["Buf__std__buf__index", "Buf__std__buf__index_checked"],
        (ViewOp::Get, true, _) => ["index__std__slice", "index_checked__std__slice"],
        (ViewOp::Replace, false, _) => [
            "Buf__std__buf__replace_at",
            "Buf__std__buf__replace_at_checked",
        ],
        (ViewOp::Replace, true, _) => ["replace_at__std__slice", "replace_at_checked__std__slice"],
    };
    if checked { checked_form } else { plain }
}

impl BodyLowerer<'_> {
    /// `i` between an index's brackets: a `usize`, or `usize::from(i)` of a `u8`, `u16` or `u32`,
    /// which every target's `usize` holds.
    pub(super) fn lower_as_index(&mut self, i: &ast::Expr, span: Span) -> (Expr, ITy) {
        let usize_ty = ITy::Fixed(IntTy::Usize);
        let (e, t) = self.lower_expr(i, Some(&usize_ty));
        let from = match self.infer.shallow_resolve(&t) {
            ITy::Fixed(w @ (IntTy::U8 | IntTy::U16 | IntTy::U32)) => ITy::Fixed(*w),
            _ => return (e, t),
        };
        let call = ExprKind::Call {
            callee: Builtin::Convert(ConvertOp::From).name().to_string(),
            targs: Vec::new(),
            caps: Vec::new(),
            args: vec![e],
        };
        let e = self.mk(call, span, usize_ty.clone());
        let targs = vec![(from, span), (usize_ty.clone(), span)];
        self.per.targs_itys.insert(e.id, targs);
        (e, usize_ty)
    }

    /// `&b[…]`, `&mut b[…]`: a range of a view, an array or bytes, or an element borrow of a
    /// view or an array (`&u8` of bytes too).
    pub(super) fn lower_index_borrow(
        &mut self,
        mutable: bool,
        base: &ast::Expr,
        index: &ast::IndexArg,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let Some(view) = self.index_view(base, index, span) else {
            return self.error_node(span);
        };
        // A range without an end reads its base twice, for its length too: a base that is no
        // path of places is bound first, as `&e`'s operand is, and so is one through an element
        // under `&mut`, whose borrow a second reading of the element would end.
        if let ast::IndexArg::Range { hi: None, .. } = index
            && !view.is_array()
            && !(read_again(base) && (!mutable || is_place(base)))
        {
            let (e, t) = self.lower_expr(&Self::byte_view(base, view, mutable), None);
            let bound = match e.kind {
                ExprKind::Var(_) => e,
                _ => self.bind_value_temp(e, &t, base.span),
            };
            let ExprKind::Var(name) = &bound.kind else {
                unreachable!("a temporary is a local")
            };
            // A scope of its own: a peek at the range leaves no local behind.
            self.push_scope();
            let name = self.bind_local(name, None, t);
            let b = Self::name_ast(&name, base.span);
            let out = self.lower_index_borrow(mutable, &b, index, span, expected);
            self.pop_scope();
            return out;
        }
        match index {
            ast::IndexArg::Range { lo, hi }
                if view.is_bytes() || !view.is_view() && !view.is_array() =>
            {
                self.lower_byte_slice(
                    mutable,
                    base,
                    view,
                    lo.as_deref(),
                    hi.as_deref(),
                    span,
                    expected,
                )
            }
            ast::IndexArg::Range { lo, hi } if view.is_view() => self.lower_view_slice(
                mutable,
                base,
                view,
                lo.as_deref(),
                hi.as_deref(),
                span,
                expected,
            ),
            ast::IndexArg::Range { lo, hi } => self.lower_array_range(
                mutable,
                base,
                view,
                lo.as_deref(),
                hi.as_deref(),
                span,
                expected,
            ),
            ast::IndexArg::Elem(i) if view.is_view() => {
                self.lower_buf_borrow(mutable, base, view, i, span, expected)
            }
            ast::IndexArg::Elem(i) if view.is_array() => {
                self.lower_array_borrow(mutable, base, view, i, span, expected)
            }
            // A base of no known type yet, or in error: its element type is not known either.
            ast::IndexArg::Elem(_) => {
                if self.peek(base, |bl, ty| bl.infer.has_unsolved(ty)) {
                    let msg = "the type of the indexed value must be known here: annotate it";
                    self.err(SRule::Type, span, msg);
                } else {
                    // What is wrong with the base was undone with the look at it. As the bytes a
                    // range takes it for it is reported here, or by the check: `!` and a
                    // capability are no view.
                    let mark = self.env.report.mark();
                    let view = Self::byte_view(base, view, false);
                    let len = Self::bytes_ast(BytesOp::Len, vec![view], span);
                    let out = self.lower_expr(&len, None);
                    if self.env.report.clean_since(mark) {
                        return out;
                    }
                }
                self.error_node(span)
            }
        }
    }

    /// `place`, a path of fields and derefs of a local, as the expression at `span` that lowers
    /// to it: the local, a temporary, is bound in the innermost scope. `None` for no such path.
    pub(super) fn place_ast(&mut self, place: &Expr, span: Span) -> Option<ast::Expr> {
        let kind = match &place.kind {
            ExprKind::Var(name) => {
                let ty = self.ity(place.id).clone();
                let name = self.bind_local(name, None, ty);
                return Some(Self::name_ast(&name, span));
            }
            ExprKind::Field(b, f) => {
                let name = f.to_string();
                ast::ExprKind::Field(
                    Box::new(self.place_ast(b, span)?),
                    ast::Ident { name, span },
                )
            }
            ExprKind::Deref(b, caps) if caps.is_empty() => {
                ast::ExprKind::Unary(ast::UnOp::Deref, Box::new(self.place_ast(b, span)?))
            }
            _ => return None,
        };
        Some(ast::Expr { kind, span })
    }

    /// The type of the elements of `base`, for a value written before `base` is lowered: `None`
    /// where it is not yet known and `base` is no place, whose type would be the lookup's own.
    pub(super) fn elem_hint(&mut self, base: &ast::Expr) -> Option<ITy> {
        let place = super::array::is_place(base);
        self.peek(base, |bl, t| {
            let t = bl.infer.resolve(&bl.view_elem(t)?);
            (place || !(bl.infer.has_unsolved(&t) || bl.infer.holds_open_region(&t))).then_some(t)
        })
    }

    /// The element type a range of `base` holds, as a message names it, when `base` is an
    /// array, a `Buf` or a slice of elements other than `u8`; `None` for bytes.
    fn range_elem(&mut self, base: &ast::Expr) -> Option<String> {
        self.peek(base, |bl, ty| {
            let t = bl.view_elem(ty)?;
            let t = bl.infer.literal_default(&t).unwrap_or(t);
            (!bl.infer.shallow_resolve(&t).is_u8()).then(|| bl.infer.zonk_lossy(&t).to_string())
        })
    }

    /// The view `base[…]` indexes, peeked once; `None`, reported as `S-Type` at `span`, when no
    /// index form takes `base` (surface.md §5): it is neither an array, a `Buf` nor a slice,
    /// through at most one borrow. A base whose type is not known yet, or is an error already
    /// reported, takes the byte form, which settles it.
    fn index_view(&mut self, base: &ast::Expr, index: &ast::IndexArg, span: Span) -> Option<View> {
        let indexable = |v: &View| v.is_view() || v.is_array();
        if let Some(view) = self.seen(base, |s| match s {
            super::Seen::View(v) if indexable(v) => Some(v.clone()),
            _ => None,
        }) {
            return Some(view);
        }
        let (view, what, known) = self.peek(base, |bl, ty| {
            let view = bl.view_of_ty(ty);
            let what = bl.unindexable(ty, &view);
            (view, what, !bl.infer.has_unsolved(ty))
        });
        if known {
            self.see(base, super::Seen::View(view.clone()));
        }
        let Some(what) = what else {
            return Some(view);
        };
        // A `Mutex` or an `Atomic` holds its payload behind its own operations: name them.
        let named = |fallback: &str| match &base.kind {
            ast::ExprKind::Name(id) => id.name.clone(),
            _ => fallback.to_string(),
        };
        let hint = match view.shape {
            Shape::Mutex => {
                let body = match index {
                    ast::IndexArg::Elem(i) => match &i.kind {
                        ast::ExprKind::Int(n, None) => format!("a[{n}]"),
                        ast::ExprKind::AsIndex(i) => match &i.kind {
                            ast::ExprKind::Name(id) => format!("a[{}]", id.name),
                            _ => "a[i]".to_string(),
                        },
                        _ => "a[i]".to_string(),
                    },
                    ast::IndexArg::Range { .. } => "…".to_string(),
                };
                format!(": lock it first, `{}.with_lock(|a| {body})`", named("m"))
            }
            Shape::Atomic => format!(": read its value first, `{}.load(SeqCst)`", named("a")),
            _ => String::new(),
        };
        self.err(SRule::Type, span, format!("cannot index {what}{hint}"));
        None
    }

    /// What an index's base of type `ty` is, as the message names it, when no index form takes
    /// it; `None` for an array, a `Buf`, a slice or bytes, an unsolved type (not an unsuffixed
    /// literal's), `Never` and an error.
    fn unindexable(&self, ty: &ITy, view: &View) -> Option<String> {
        if view.is_view() || view.is_array() {
            return None;
        }
        let inner = match self.infer.shallow_resolve(ty) {
            ITy::Borrow(_, t, _) => self.infer.shallow_resolve(t),
            other => other,
        };
        match inner {
            ITy::Var(_) if self.infer.is_literal(inner) => Some("an integer literal".into()),
            ITy::Var(_) if self.infer.is_float_literal(inner) => Some("a float literal".into()),
            ITy::Var(_) | ITy::Never | ITy::Error => None,
            _ => Some(format!("a value of type `{}`", self.infer.zonk_shown(ty))),
        }
    }

    /// A call of byte built-in `op`, which `lower_builtin_call` checks like any other call.
    fn bytes_ast(op: BytesOp, args: Vec<ast::Expr>, span: Span) -> ast::Expr {
        Self::prim_ast(ast::Prim::Builtin(Builtin::Bytes(op)), args, span)
    }

    /// The view argument of a byte built-in: `&base` (`&mut base`) for a byte array or view
    /// place, and a borrow of one itself; the call views a byte array as the built-in takes it
    /// (`unsize_arg`).
    pub(super) fn byte_view(base: &ast::Expr, view: View, mutable: bool) -> ast::Expr {
        match view.borrow {
            Some(_) => base.clone(),
            None => ast::Expr {
                kind: ast::ExprKind::Borrow(mutable, Box::new(base.clone())),
                span: base.span,
            },
        }
    }

    /// `&v[i]` and `&mut v[i]` on a `Buf<T>`: `buf_ref(VIEW, i)` and `buf_mut(VIEW, i)`, or the
    /// `_checked` forms under `Panic`. The borrow's origin is the buffer, so it ends at any call
    /// handed `&mut v` (R-ShapeStable); `T` need not be `copy`.
    pub(super) fn lower_buf_borrow(
        &mut self,
        mutable: bool,
        base: &ast::Expr,
        view: View,
        idx: &ast::Expr,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let slice = view.shape == Shape::Slice;
        let name = view_fn(
            ViewOp::Borrow,
            slice,
            mutable,
            self.caps.has(RootEffect::Panic),
        );
        let view = Self::buf_view(base, view, mutable);
        self.lower_std_call(name, &[view, idx.clone()], span, expected)
    }

    /// `&v[lo..hi]` and `&mut v[lo..hi]` on a `Buf<T>` or a `[T]`: `buf_slice(&v, lo, hi)` and
    /// `buf_slice_mut(&mut v, lo, hi)` (`slice_sub` and `slice_sub_mut` on a slice), or the
    /// `_checked` forms under `Panic`. A missing `lo` is `0`; a missing `hi` is `v.len`, `v` then a
    /// path of places, evaluated twice (`lower_index_borrow`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_view_slice(
        &mut self,
        mutable: bool,
        base: &ast::Expr,
        view: View,
        lo: Option<&ast::Expr>,
        hi: Option<&ast::Expr>,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let lo = lo.cloned().unwrap_or(ast::Expr {
            kind: ast::ExprKind::Int(0, None),
            span,
        });
        let hi = match hi {
            Some(h) => h.clone(),
            None => {
                let len = ast::Ident {
                    name: "len".to_string(),
                    span,
                };
                ast::Expr {
                    kind: ast::ExprKind::Field(Box::new(base.clone()), len),
                    span,
                }
            }
        };
        let slice = view.shape == Shape::Slice;
        let name = view_fn(
            ViewOp::Range,
            slice,
            mutable,
            self.caps.has(RootEffect::Panic),
        );
        let view = Self::buf_view(base, view, mutable);
        self.lower_std_call(name, &[view, lo, hi], span, expected)
    }

    /// `v[i]` on a `Buf<T>` is `buf_get_checked(&v, i)` under `Panic`, else `buf_get(&v, i)`,
    /// whose bound `i < v.len` the checker proves (R-EntryFact). `T` must be `copy`.
    fn lower_buf_read(
        &mut self,
        base: &ast::Expr,
        view: View,
        idx: &ast::Expr,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let slice = view.shape == Shape::Slice;
        let name = view_fn(ViewOp::Get, slice, false, self.caps.has(RootEffect::Panic));
        let view = Self::buf_view(base, view, false);
        // An element whose type is known is of that: what is expected would only be asked of the
        // container, and an index may be a `u32` where a `usize` is expected.
        let known = self.seen(base, |s| matches!(s, super::Seen::View(_)).then_some(()));
        let expected = expected.filter(|t| known.is_none() || self.infer.has_unsolved(t));
        self.lower_std_call(name, &[view, idx.clone()], span, expected)
    }

    /// `replace(&mut v[i], x)` on a `Buf<T>` or `Slice` element: `buf_replace`/`slice_replace`
    /// (`_checked` under `Panic`), which hands the old element back. `None` for any other
    /// first argument.
    pub(super) fn lower_element_replace(
        &mut self,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> Option<(Expr, ITy)> {
        let [place, value] = args else { return None };
        let ast::ExprKind::Borrow(true, elem) = &place.kind else {
            return None;
        };
        let ast::ExprKind::Index {
            base,
            index: ast::IndexArg::Elem(idx),
        } = &elem.kind
        else {
            return None;
        };
        let view = self.view_of(base);
        if let Shape::Array { .. } = view.shape {
            let (i, x) = ((**idx).clone(), value.clone());
            let replace = self.with_array_arg(base, &view, true, |a| {
                Self::array_ast(crate::syntax::ArrayOp::Replace, vec![a, i, x], span)
            });
            return Some(self.lower_expr(&replace, expected));
        }
        if !view.is_view() {
            return None;
        }
        let slice = view.shape == Shape::Slice;
        let name = view_fn(
            ViewOp::Replace,
            slice,
            true,
            self.caps.has(RootEffect::Panic),
        );
        let view = if slice {
            Self::buf_view(base, view, true)
        } else {
            Self::byte_view(base, view, true)
        };
        let args = vec![view, (**idx).clone(), value.clone()];
        Some(self.lower_expr(&Self::prim_ast(ast::Prim::Std(name), args, span), expected))
    }

    /// `v[i] = x` on a `Buf<T>`: `x` is bound first, in each form. For a `copy` `T` it is
    /// `*(&mut v[i]) = x`: an element borrow, no drop. So is an `op=` of one, or a write to a slice's,
    /// under `Panic`: nothing is lost where the index is out of bounds, so the `panic` may unwind,
    /// where `replace_at_checked`'s may not. Otherwise the element it replaces is bound
    /// to a fresh local in a block, so the implicit drops destroy it (surface.md §9). An `op=`
    /// binds the index next and reads the old element, so `v` is borrowed one at a time.
    #[allow(clippy::too_many_arguments)]
    fn lower_buf_assign(
        &mut self,
        op: ast::AssignOp,
        base: &ast::Expr,
        view: View,
        idx: &ast::Expr,
        value: &ast::Expr,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let copy = matches!(view.shape, Shape::Buf { copy_elem: true });
        let bin = compound_op(op);
        let place = is_place(base);
        let under_panic = place
            && (bin.is_some() || !copy)
            && self.caps.has(RootEffect::Panic)
            && (self.elem_hint(base)).is_some_and(|t| self.ity_is_copy(&t));
        if bin.is_none() && copy || bin.is_some() && !place || under_panic {
            // `v[i] = x` is `*(&mut v[i]) = x`. The value is bound first, then the element borrow
            // (bound to a local, so the store is through a place), so `v` is not borrowed while `x`
            // is evaluated. So is `v[i] op= x` where `v` holds an index or a call, run once; an
            // `i` that may run code is then a statement of its own after `v`'s, so each may
            // bind temporaries.
            self.next_b += 1;
            let k = self.next_b;
            let (bv, bp) = (format!("__bv{k}"), format!("__bp{k}"));
            let bind = |name: String, init: ast::Expr| ast::Stmt::Let {
                name: ast::Ident { name, span },
                ty: None,
                init,
                span,
            };
            let mut stmts = vec![bind(bv.clone(), value.clone())];
            let (mut base, mut idx) = (base.clone(), idx.clone());
            if bin.is_some() && !path(&idx) {
                let bi = format!("__bi{k}");
                if !place {
                    let ba = format!("__ba{k}");
                    stmts.push(bind(ba.clone(), Self::byte_view(&base, view, true)));
                    base = Self::name_ast(&ba, span);
                }
                stmts.push(bind(bi.clone(), idx));
                idx = Self::name_ast(&bi, span);
            }
            let elem = ast::Expr {
                kind: ast::ExprKind::Index {
                    base: Box::new(base),
                    index: ast::IndexArg::Elem(Box::new(idx)),
                },
                span,
            };
            let borrow = ast::Expr {
                kind: ast::ExprKind::Borrow(true, Box::new(elem)),
                span,
            };
            stmts.push(bind(bp.clone(), borrow));
            let target = ast::Expr {
                kind: ast::ExprKind::Unary(ast::UnOp::Deref, Box::new(Self::name_ast(&bp, span))),
                span,
            };
            let store = ast::Expr {
                kind: ast::ExprKind::Assign {
                    op,
                    place: Box::new(target),
                    value: Box::new(Self::name_ast(&bv, span)),
                },
                span,
            };
            let block = ast::Expr {
                kind: ast::ExprKind::Block(ast::Block {
                    stmts,
                    tail: Some(Box::new(store)),
                    span,
                    end: span,
                }),
                span,
            };
            return self.lower_expr(&block, expected);
        }
        self.next_b += 1;
        let k = self.next_b;
        let bind = |name: String, init: ast::Expr| ast::Stmt::Let {
            name: ast::Ident { name, span },
            ty: None,
            init,
            span,
        };
        let bv = format!("__bv{k}");
        if bin.is_none()
            && let Some(elem) = self.elem_hint(base)
        {
            self.let_types.insert(bv.clone(), elem);
        }
        let mut stmts = vec![bind(bv.clone(), value.clone())];
        let (index, new_val) = match bin {
            None => (idx.clone(), Self::name_ast(&bv, span)),
            Some(bin) => {
                let (bi, bx) = (format!("__bi{k}"), format!("__bx{k}"));
                stmts.push(bind(bi.clone(), idx.clone()));
                let old = ast::Expr {
                    kind: ast::ExprKind::Index {
                        base: Box::new(base.clone()),
                        index: ast::IndexArg::Elem(Box::new(Self::name_ast(&bi, span))),
                    },
                    span,
                };
                let new_val = ast::Expr {
                    kind: ast::ExprKind::Binary(
                        bin,
                        Box::new(old),
                        Box::new(Self::name_ast(&bv, span)),
                    ),
                    span,
                };
                stmts.push(bind(bx.clone(), new_val));
                (Self::name_ast(&bi, span), Self::name_ast(&bx, span))
            }
        };
        let slice = view.shape == Shape::Slice;
        let name = view_fn(
            ViewOp::Replace,
            slice,
            true,
            self.caps.has(RootEffect::Panic),
        );
        let view = if slice {
            Self::buf_view(base, view, true)
        } else {
            Self::byte_view(base, view, true)
        };
        let replace = Self::prim_ast(ast::Prim::Std(name), vec![view, index, new_val], span);
        stmts.push(bind(format!("__bo{k}"), replace));
        let block = ast::Expr {
            kind: ast::ExprKind::Block(ast::Block {
                stmts,
                tail: None,
                span,
                end: span,
            }),
            span,
        };
        self.lower_expr(&block, expected)
    }

    /// `v.len()` on a `Buf<T>` or a `Slice` is the field `v.len`. `v.swap(i, j)`,
    /// `v.insert(i, x)`, `v.remove(i)` and `v.swap_remove(i)` on a `Buf<T>` are its methods
    /// that require their index facts (R-EntryFact), or their `_checked` ones under `Panic`
    /// (decision 828). `full` is the receiver as the method takes it (`v` for `len`, else
    /// `&mut v`), then the arguments.
    pub(super) fn lower_buf_method(
        &mut self,
        full: &[ast::Expr],
        mname: &str,
        targs: Option<&[ast::Ty]>,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        if targs.is_some_and(|ts| !ts.is_empty()) {
            self.err(
                SRule::Type,
                span,
                format!("`{mname}` takes no type arguments"),
            );
        }
        let arity = match mname {
            "remove" | "swap_remove" => 1,
            "swap" | "insert" => 2,
            _ => 0,
        };
        if full.len() != arity + 1 {
            self.err(
                SRule::Type,
                span,
                format!("`{mname}` takes {arity} argument(s)"),
            );
            return self.error_node(span);
        }
        if mname == "len" {
            let field = ast::Expr {
                kind: ast::ExprKind::Field(
                    Box::new(full[0].clone()),
                    ast::Ident {
                        name: "len".to_string(),
                        span,
                    },
                ),
                span,
            };
            return self.lower_expr(&field, expected);
        }
        let callee = match (mname, self.caps.has(RootEffect::Panic)) {
            ("swap", false) => "Buf__std__buf__swap",
            ("swap", true) => "Buf__std__buf__swap_checked",
            ("insert", false) => "Buf__std__buf__insert",
            ("insert", true) => "Buf__std__buf__insert_checked",
            ("remove", false) => "Buf__std__buf__remove",
            ("remove", true) => "Buf__std__buf__remove_checked",
            ("swap_remove", false) => "Buf__std__buf__swap_remove",
            _ => "Buf__std__buf__swap_remove_checked",
        };
        self.lower_std_call(callee, full, span, expected)
    }

    /// `b[i]` of a byte view is `byte_at(view, i)`, of a `Buf` or another view its std
    /// function's, of an array (a byte array too) `array_get`; a range is a view and is written
    /// under `&` only.
    pub(super) fn lower_byte_read(
        &mut self,
        base: &ast::Expr,
        index: &ast::IndexArg,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let Some(view) = self.index_view(base, index, span) else {
            return self.error_node(span);
        };
        match index {
            ast::IndexArg::Elem(i) => {
                if view.is_view() && !view.is_bytes() {
                    return self.lower_buf_read(base, view, i, span, expected);
                }
                if view.is_array() {
                    return self.lower_array_read(base, view, i, span, expected);
                }
                let arg = Self::byte_view(base, view, false);
                let args = [arg, (**i).clone()];
                self.lower_builtin_call(
                    Builtin::Bytes(BytesOp::At),
                    None,
                    None,
                    &args,
                    span,
                    expected,
                )
            }
            ast::IndexArg::Range { .. } => {
                let msg = match self.range_elem(base) {
                    Some(t) => format!(
                        "a range of `{t}` elements is a view: write `&b[lo..hi]` or \
                         `&mut b[lo..hi]`, or call a slice method on it \
                         (`b[lo..hi].copy_from_slice(&src)`)"
                    ),
                    None => "a byte range is a view: write `&b[lo..hi]` or `&mut b[lo..hi]`".into(),
                };
                self.err(SRule::Type, span, msg);
                self.error_node(span)
            }
        }
    }

    /// `&b[lo..hi]` is `slice(view, lo, hi)` and `&mut b[lo..hi]` is `slice_mut(view, lo, hi)`. A
    /// missing `lo` is 0; a missing `hi` is the length `N` of a `[u8; N]`, and otherwise
    /// `bytes_len` of the same view, evaluated twice (`lower_index_borrow`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_byte_slice(
        &mut self,
        mutable: bool,
        base: &ast::Expr,
        view: View,
        lo: Option<&ast::Expr>,
        hi: Option<&ast::Expr>,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let lo = lo.cloned().unwrap_or(ast::Expr {
            kind: ast::ExprKind::Int(0, None),
            span,
        });
        let fixed = match &view.shape {
            Shape::Array { len, .. } => Some(len.clone()),
            _ => None,
        };
        let view = Self::byte_view(base, view, mutable);
        let hi = match hi {
            Some(h) => h.clone(),
            None => match fixed {
                // A `const` length is the `const` (`Bytes[N]` ends at `N`).
                Some(Len::Const(c, _)) => ast::Expr {
                    kind: ast::ExprKind::Const(c.to_string()),
                    span,
                },
                Some(Len::Lit(n)) => ast::Expr {
                    kind: ast::ExprKind::Int(n, None),
                    span,
                },
                None => Self::bytes_ast(BytesOp::Len, vec![view.clone()], span),
            },
        };
        let op = if mutable {
            BytesOp::SliceMut
        } else {
            BytesOp::Slice
        };
        let args = [view, lo, hi];
        self.lower_builtin_call(Builtin::Bytes(op), None, None, &args, span, expected)
    }

    /// `b[i] = v` and `b[i] op= v`: the value and the index are bound first, then
    /// `byte_set(&mut b, i, v)`; `op=` reads `b[i]` into a temporary before the write.
    pub(super) fn lower_byte_assign(
        &mut self,
        op: ast::AssignOp,
        base: &ast::Expr,
        index: &ast::IndexArg,
        value: &ast::Expr,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let Some(view) = self.index_view(base, index, span) else {
            return self.error_node(span);
        };
        let ast::IndexArg::Elem(idx) = index else {
            let msg = match self.range_elem(base) {
                Some(t) => format!(
                    "a range of `{t}` elements is a view, not a place: assign to one element \
                     `b[i]`, or copy into the range with `b[lo..hi].copy_from_slice(&src)`"
                ),
                None => "a byte range is a view, not a place: assign to one byte `b[i]`".into(),
            };
            self.err(SRule::Type, span, msg);
            return self.error_node(span);
        };
        if view.is_array() {
            return self.lower_array_assign(op, base, view, idx, value, span, expected);
        }
        // `b[i] op= x` whose base holds an index or a call goes through one borrow of the byte.
        let once = view.is_view() && compound_op(op).is_some() && !is_place(base);
        if view.is_view() && !view.is_bytes() || once {
            return self.lower_buf_assign(op, base, view, idx, value, span, expected);
        }
        self.next_b += 1;
        let k = self.next_b;
        let (bv, bi) = (format!("__bv{k}"), format!("__bi{k}"));
        let u8_ty = ast::Ty {
            kind: ast::TyKind::Fixed(IntTy::U8),
            span,
        };
        let bind = |name: &str, ty: Option<ast::Ty>, init: ast::Expr| ast::Stmt::Let {
            name: ast::Ident {
                name: name.to_string(),
                span,
            },
            ty,
            init,
            span,
        };
        let mut stmts = vec![
            bind(&bv, Some(u8_ty.clone()), value.clone()),
            bind(
                &bi,
                Some(ast::Ty {
                    kind: ast::TyKind::Fixed(IntTy::Usize),
                    span,
                }),
                (**idx).clone(),
            ),
        ];
        let new_val = match compound_op(op) {
            None => Self::name_ast(&bv, span),
            Some(bin) => {
                let old = ast::Expr {
                    kind: ast::ExprKind::Index {
                        base: Box::new(base.clone()),
                        index: ast::IndexArg::Elem(Box::new(Self::name_ast(&bi, span))),
                    },
                    span,
                };
                let rhs = ast::Expr {
                    kind: ast::ExprKind::Binary(
                        bin,
                        Box::new(old),
                        Box::new(Self::name_ast(&bv, span)),
                    ),
                    span,
                };
                let bo = format!("__bo{k}");
                stmts.push(bind(&bo, Some(u8_ty), rhs));
                Self::name_ast(&bo, span)
            }
        };
        let view = Self::byte_view(base, view, true);
        let call = Self::bytes_ast(
            BytesOp::Set,
            vec![view, Self::name_ast(&bi, span), new_val],
            span,
        );
        let block = ast::Block {
            stmts,
            tail: Some(Box::new(call)),
            span,
            end: span,
        };
        self.lower_expr(
            &ast::Expr {
                kind: ast::ExprKind::Block(block),
                span,
            },
            expected,
        )
    }

    /// `[x; n]`: `array_repeat(x, n)` (R-Array), `n` a literal or a `const` (decision 471); a
    /// byte array's too, `[0u8; n]` the zeroed one.
    pub(super) fn lower_array_repeat(
        &mut self,
        elem: &ast::Expr,
        len: &ast::Expr,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        const LEN: &str = "an array repeat `[x; N]` takes a literal or `const` length `N`";
        let len = match &len.kind {
            ast::ExprKind::Int(n, _) => ast::Expr {
                kind: ast::ExprKind::Int(*n, None),
                span: len.span,
            },
            ast::ExprKind::Name(_) | ast::ExprKind::Path(_) => len.clone(),
            _ => {
                self.err(SRule::Type, len.span, LEN);
                return self.error_node(span);
            }
        };
        let args = [elem.clone(), len];
        self.lower_array_prim(crate::syntax::ArrayOp::Repeat, &args, span, expected)
    }
}
