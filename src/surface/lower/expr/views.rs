//! Byte and buffer sugar (surface.md §10, decision 389 B3): indexing, ranges, element borrows
//! and methods on `[u8; N]`, `&[u8]`, `Str`, `Buf<T>` and `Slice[r] T`; an inline array's
//! (`[T; N]`) are in `array.rs`.

use super::BodyLowerer;
use super::arith::compound_op;
use super::types::{Shape, View};
use crate::surface::lower::ity::ITy;
use crate::surface::{SRule, ast};
use crate::syntax::RootEffect;
use crate::syntax::{Builtin, BytesOp, Expr, IntTy, Len, Span};

/// An element or range operation on a `Buf<T>` or `Slice[r] T` view.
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

/// The std function `op` calls on a buffer (`slice`: a slice view), `mutable`, `checked` under
/// `Panic`: a method of `std::buf`'s `Buf`, or a function of `std::slice`.
fn view_fn(op: ViewOp, slice: bool, mutable: bool, checked: bool) -> &'static str {
    let [plain, checked_form] = match (op, slice, mutable) {
        (ViewOp::Borrow, false, false) => {
            ["Buf__std__buf__get_ref", "Buf__std__buf__get_ref_checked"]
        }
        (ViewOp::Borrow, false, true) => {
            ["Buf__std__buf__get_mut", "Buf__std__buf__get_mut_checked"]
        }
        (ViewOp::Borrow, true, false) => ["get_ref__std__slice", "get_ref_checked__std__slice"],
        (ViewOp::Borrow, true, true) => ["get_mut__std__slice", "get_mut_checked__std__slice"],
        (ViewOp::Range, false, false) => ["Buf__std__buf__slice", "Buf__std__buf__slice_checked"],
        (ViewOp::Range, false, true) => [
            "Buf__std__buf__slice_mut",
            "Buf__std__buf__slice_mut_checked",
        ],
        (ViewOp::Range, true, false) => ["range__std__slice", "range_checked__std__slice"],
        (ViewOp::Range, true, true) => ["range_mut__std__slice", "range_mut_checked__std__slice"],
        (ViewOp::Get, false, _) => ["Buf__std__buf__get", "Buf__std__buf__get_checked"],
        (ViewOp::Get, true, _) => ["get__std__slice", "get_checked__std__slice"],
        (ViewOp::Replace, false, _) => [
            "Buf__std__buf__replace_at",
            "Buf__std__buf__replace_at_checked",
        ],
        (ViewOp::Replace, true, _) => ["replace_at__std__slice", "replace_at_checked__std__slice"],
    };
    if checked { checked_form } else { plain }
}

impl BodyLowerer<'_> {
    /// `&b[…]`, `&mut b[…]`: a range of a view or of bytes, or an element borrow of a view.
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
        if let ast::IndexArg::Range { .. } = index
            && view.is_view()
            && self.expects_byte_view(base, expected)
        {
            // A `Buf<u8>`'s or `&Slice<u8>`'s range where a byte view is expected: its bytes, as
            // `slice_bytes(&v[a..b])` written, the conversion Rust's deref coercion makes.
            let kind = ast::ExprKind::Index {
                base: Box::new(base.clone()),
                index: index.clone(),
            };
            let range = ast::Expr { kind, span };
            let range = ast::Expr {
                kind: ast::ExprKind::Borrow(mutable, Box::new(range)),
                span,
            };
            let call = super::route::slice_bytes(mutable, range, span);
            return self.lower_expr(&call, expected);
        }
        match index {
            ast::IndexArg::Range { lo, hi } if view.is_view() => self.lower_view_slice(
                mutable,
                base,
                view,
                lo.as_deref(),
                hi.as_deref(),
                span,
                expected,
            ),
            ast::IndexArg::Range { lo, hi } if matches!(view.shape, Shape::Array { .. }) => self
                .lower_array_range(
                    mutable,
                    base,
                    view,
                    lo.as_deref(),
                    hi.as_deref(),
                    span,
                    expected,
                ),
            ast::IndexArg::Range { lo, hi } => self.lower_byte_slice(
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
            ast::IndexArg::Elem(i) if matches!(view.shape, Shape::Array { .. }) => {
                self.lower_array_borrow(mutable, base, view, i, span, expected)
            }
            ast::IndexArg::Elem(_) => {
                self.err(
                    SRule::Type,
                    span,
                    "a borrow of one byte (`&b[i]`) is not supported yet: read the byte with `b[i]`, or borrow a one-byte view `&b[i..i + 1]`",
                );
                self.error_node(span)
            }
        }
    }

    /// The element type a range of `base` holds, as a message names it, when `base` is an
    /// array, a `Buf` or a slice; `None` for bytes.
    fn range_elem(&mut self, base: &ast::Expr) -> Option<String> {
        let t = self.peek(base, |bl, ty| bl.view_elem(ty))?;
        Some(self.infer.zonk_lossy(&t).to_string())
    }

    /// The view `base[…]` indexes, peeked once; `None`, reported as `S-Type` at `span`, when no
    /// index form takes `base` (surface.md §5): it is neither an array, a `Buf`, a slice nor
    /// bytes, through at most one borrow. A base whose type is not known yet, or is an error
    /// already reported, takes the byte form, which settles it.
    fn index_view(&mut self, base: &ast::Expr, index: &ast::IndexArg, span: Span) -> Option<View> {
        let indexable =
            |v: &View| v.is_view() || matches!(v.shape, Shape::Array { .. } | Shape::Bytes(_));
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
                        ast::ExprKind::Name(id) => format!("a[{}]", id.name),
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
        if view.is_view() || matches!(view.shape, Shape::Array { .. } | Shape::Bytes(_)) {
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

    /// The view argument of a byte built-in: `&base` (`&mut base`) for a `Bytes[n]` place, and the
    /// `&Bytes` value itself, whose unsizing is checked at the call argument (R-Bytes).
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

    /// `&v[lo..hi]` and `&mut v[lo..hi]` on a `Buf<T>` or a `Slice[r] T`: `buf_slice(&v, lo, hi)` and
    /// `buf_slice_mut(&mut v, lo, hi)` (`slice_sub` and `slice_sub_mut` on a slice), or the
    /// `_checked` forms under `Panic`. A missing `lo` is `0`; a missing `hi` is `v.len`, so the base
    /// must be a name, a field or a deref, which is evaluated twice.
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
            None if matches!(
                base.kind,
                ast::ExprKind::Name(_)
                    | ast::ExprKind::Field(..)
                    | ast::ExprKind::Unary(ast::UnOp::Deref, _)
            ) =>
            {
                let len = ast::Ident {
                    name: "len".to_string(),
                    span,
                };
                ast::Expr {
                    kind: ast::ExprKind::Field(Box::new(base.clone()), len),
                    span,
                }
            }
            None => {
                self.err(
                    SRule::Type,
                    span,
                    "a range without an end (`v[a..]`), and a slice or byte method of a `Buf`, needs the `Buf` or slice in a place, and this one is a temporary: bind it first, `let v = …;`, and use `v`",
                );
                return self.error_node(span);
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

    /// `v[i] = x` on a `Buf<T>`. For a `copy` `T` it is `*(&mut v[i]) = x`: an element borrow,
    /// no drop. Otherwise the new element is bound to a fresh local in a block, so the element it
    /// replaces is destroyed by the implicit drops (surface.md §9). An `op=` binds the index and
    /// reads the old element first, so `v` is borrowed one at a time.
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
        if matches!(op, ast::AssignOp::Set) && copy {
            // `v[i] = x` is `*(&mut v[i]) = x`. The value is bound first, then the element borrow
            // (bound to a local, so the store is through a place), so `v` is not borrowed while `x`
            // is evaluated.
            self.next_b += 1;
            let k = self.next_b;
            let (bv, bp) = (format!("__bv{k}"), format!("__bp{k}"));
            let bind = |name: String, init: ast::Expr| ast::Stmt::Let {
                name: ast::Ident { name, span },
                ty: None,
                init,
                span,
            };
            let elem = ast::Expr {
                kind: ast::ExprKind::Index {
                    base: Box::new(base.clone()),
                    index: ast::IndexArg::Elem(Box::new(idx.clone())),
                },
                span,
            };
            let borrow = ast::Expr {
                kind: ast::ExprKind::Borrow(true, Box::new(elem)),
                span,
            };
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
                    stmts: vec![bind(bv, value.clone()), bind(bp, borrow)],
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
        let mut stmts = Vec::new();
        let (index, new_val) = match compound_op(op) {
            None => (idx.clone(), value.clone()),
            Some(bin) => {
                let (bi, bv) = (format!("__bi{k}"), format!("__bv{k}"));
                stmts.push(bind(bi.clone(), idx.clone()));
                let old = ast::Expr {
                    kind: ast::ExprKind::Index {
                        base: Box::new(base.clone()),
                        index: ast::IndexArg::Elem(Box::new(Self::name_ast(&bi, span))),
                    },
                    span,
                };
                stmts.push(bind(bv.clone(), old));
                let new_val = ast::Expr {
                    kind: ast::ExprKind::Binary(
                        bin,
                        Box::new(Self::name_ast(&bv, span)),
                        Box::new(value.clone()),
                    ),
                    span,
                };
                (Self::name_ast(&bi, span), new_val)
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

    /// `b[i]` is `byte_at(view, i)`; a byte range is a view and is written under `&` only.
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
                if view.is_view() {
                    return self.lower_buf_read(base, view, i, span, expected);
                }
                if let Shape::Array { .. } = view.shape {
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
    /// missing `lo` is 0; a missing `hi` is the literal `n` of a `Bytes[n]` place, and otherwise
    /// `bytes_len` of the same view (so the base must be a place).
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
            Shape::Bytes(n) => n.clone(),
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
                None if matches!(
                    base.kind,
                    ast::ExprKind::Name(_) | ast::ExprKind::Field(..) | ast::ExprKind::ByteStr(_)
                ) =>
                {
                    Self::bytes_ast(BytesOp::Len, vec![view.clone()], span)
                }
                None => {
                    self.err(
                        SRule::Type,
                        span,
                        "a byte range without an end needs a place base",
                    );
                    return self.error_node(span);
                }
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
        if let Shape::Array { .. } = view.shape {
            return self.lower_array_assign(op, base, view, idx, value, span, expected);
        }
        if view.is_view() {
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

    /// `[x; n]` of bytes is `bytes_new(n)`, a zeroed `Bytes[n]` (decision 389 B3), `n` a literal
    /// or a `const` (decision 471); unless `x` is the literal `0`, `x` is evaluated once, first,
    /// and a counted loop stores it in every byte with the proved `byte_set` (decision 4299).
    /// Of any other element type it is `array_repeat(x, n)` (R-Array).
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
        if !self.byte_array_elems(std::slice::from_ref(elem), expected) {
            let args = [elem.clone(), len];
            return self.lower_array_prim(crate::syntax::ArrayOp::Repeat, &args, span, expected);
        }
        let zero = matches!(
            elem.kind,
            ast::ExprKind::Int(0, None | Some(IntTy::U8)) | ast::ExprKind::Byte(0)
        );
        let args = [len.clone()];
        let exp = if zero { expected } else { None };
        let (new, ty) = self.lower_builtin_call(Builtin::BytesNew, None, None, &args, span, exp);
        // `bytes_new` types as `Bytes[N]` only for a literal or a `const` `N`.
        if !matches!(ty, ITy::Bytes(Some(_))) {
            self.err(SRule::Type, len.span, LEN);
            return (new, ty);
        }
        if zero {
            return (new, ty);
        }
        self.next_b += 1;
        let k = self.next_b;
        let (arr, x, i) = (format!("__ba{k}"), format!("__bx{k}"), format!("__bi{k}"));
        let fill = Self::byte_fill(&arr, Self::name_ast(&i, span), Self::name_ast(&x, span));
        let each = ast::ExprKind::For {
            label: None,
            var: ast::Ident {
                name: i.clone(),
                span,
            },
            lo: Box::new(ast::Expr {
                kind: ast::ExprKind::Int(0, Some(IntTy::Usize)),
                span,
            }),
            hi: Box::new(len),
            inclusive: false,
            body: ast::Block {
                stmts: vec![ast::Stmt::Expr(fill)],
                tail: None,
                span,
                end: span,
            },
        };
        let u8_ty = ast::Ty {
            kind: ast::TyKind::Fixed(IntTy::U8),
            span,
        };
        let new = self.lowered_ast(new);
        let stmts = vec![
            Self::let_ast(&x, Some(u8_ty), elem.clone()),
            Self::let_ast(&arr, None, new),
            ast::Stmt::Expr(ast::Expr { kind: each, span }),
        ];
        self.lower_byte_array(stmts, &arr, span, expected)
    }

    /// `[a, b, …]` of `n` bytes is `bytes_new(n)`, then each element that is not the literal `0`
    /// evaluated in order and stored by the proved `byte_set` (decision 4299). Of any other
    /// element type it is the Core W array literal (R-Array).
    pub(super) fn lower_array_list(
        &mut self,
        elems: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        if !self.byte_array_elems(elems, expected) {
            return self.lower_core_array_list(elems, span, expected);
        }
        let n = ast::Expr {
            kind: ast::ExprKind::Int(elems.len() as u64, None),
            span,
        };
        let zero = |e: &ast::Expr| {
            matches!(
                e.kind,
                ast::ExprKind::Int(0, None | Some(IntTy::U8)) | ast::ExprKind::Byte(0)
            )
        };
        if elems.iter().all(zero) {
            return self.lower_builtin_call(Builtin::BytesNew, None, None, &[n], span, expected);
        }
        let (new, _) = self.lower_builtin_call(Builtin::BytesNew, None, None, &[n], span, None);
        self.next_b += 1;
        let arr = format!("__ba{}", self.next_b);
        let mut stmts = vec![Self::let_ast(&arr, None, self.lowered_ast(new))];
        for (i, e) in elems.iter().enumerate().filter(|(_, e)| !zero(e)) {
            let at = ast::Expr {
                kind: ast::ExprKind::Int(i as u64, None),
                span: e.span,
            };
            stmts.push(ast::Stmt::Expr(Self::byte_fill(&arr, at, e.clone())));
        }
        self.lower_byte_array(stmts, &arr, span, expected)
    }

    /// Whether an array literal's elements are bytes: the expected type is a byte array, or,
    /// with no array type expected, each element is a `u8` (a byte literal is one) or an integer
    /// whose type is still open (an unsuffixed literal's), and one is a `u8`: the open ones take
    /// `u8`, as a literal operand takes the other operand's type, so `[b'+', id, 0, 0]` is a
    /// `[u8; 4]`. With no `u8` among them (`[0; N]`, `[0, 1]`) it is `[Int; N]`, as in Rust.
    /// Otherwise the literal is an inline array (R-Array).
    fn byte_array_elems(&mut self, elems: &[ast::Expr], expected: Option<&ITy>) -> bool {
        match expected.map(|t| self.infer.shallow_resolve(t)) {
            Some(ITy::Bytes(_)) => return true,
            Some(ITy::Array(..)) => return false,
            _ => {}
        }
        let mut byte = elems.is_empty();
        for e in elems {
            // `Some(true)` a `u8`, `Some(false)` an open integer, `None` anything else.
            let class = if matches!(e.kind, ast::ExprKind::Byte(_)) {
                Some(true)
            } else {
                self.peek(e, |bl, t| match bl.infer.resolve(t) {
                    ITy::Fixed(IntTy::U8) | ITy::Error | ITy::Never => Some(true),
                    _ if bl.infer.is_literal(t) => Some(false),
                    _ => None,
                })
            };
            match class {
                Some(b) => byte |= b,
                None => return false,
            }
        }
        byte
    }

    /// `byte_set(&mut arr, at, v)`, the proved form: an array literal's indices are in range.
    fn byte_fill(arr: &str, at: ast::Expr, v: ast::Expr) -> ast::Expr {
        let span = v.span;
        let view = ast::Expr {
            kind: ast::ExprKind::Borrow(true, Box::new(Self::name_ast(arr, span))),
            span,
        };
        let set = ast::Prim::Proved(Builtin::Bytes(BytesOp::Set));
        Self::prim_ast(set, vec![view, at, v], span)
    }

    /// `let name[: ty] = init;`, a binding the elaboration introduces.
    fn let_ast(name: &str, ty: Option<ast::Ty>, init: ast::Expr) -> ast::Stmt {
        let span = init.span;
        ast::Stmt::Let {
            name: ast::Ident {
                name: name.to_string(),
                span,
            },
            ty,
            init,
            span,
        }
    }

    /// The block `{ stmts arr }` an array literal elaborates to.
    fn lower_byte_array(
        &mut self,
        stmts: Vec<ast::Stmt>,
        arr: &str,
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let block = ast::Block {
            stmts,
            tail: Some(Box::new(Self::name_ast(arr, span))),
            span,
            end: span,
        };
        let block = ast::Expr {
            kind: ast::ExprKind::Block(block),
            span,
        };
        self.lower_expr(&block, expected)
    }
}
