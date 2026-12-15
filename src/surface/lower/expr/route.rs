//! Methods that are a std module's functions (surface.md §10, "Routed methods"): `x.m(a, …)` is
//! `std::<module>::m(v, a, …)` where `x` is of the receiver kind a row of `ROUTES` names, the
//! module declares a `pub fn m` whose first parameter takes that kind, and `m` is none of the
//! row's exceptions; `v` is the receiver as that parameter takes it. One table for `std::slice`,
//! `std::bytes` and `std::iter`, each row the methods Rust gives `[T]`, `[u8]` and an
//! `Iterator`. A routed function is a fallback, never an override: a method the receiver's
//! type declares, or a trait gives at the receiver, wins over every row. And the one conversion
//! between the two views the surface makes: a `Buf<u8>`'s (or `&Slice<u8>`'s) range where a
//! byte view is expected is `slice_bytes` of it (`expects_byte_view`).

use super::BodyLowerer;
use super::types::{BUF, Shape, View};
use crate::surface::lower::ity::ITy;
use crate::surface::{SRule, ast};
use crate::syntax::{Builtin, Expr, IntTy, Mutability, RawOp, RootEffect, Span, Ty};

/// A kind of receiver whose methods include a std module's functions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    /// A slice view `&[T]`, an array `[T; N]` or a `Buf<T>`, and a range of one (decision
    /// 10541): Rust's `[T]` methods, which reach `[T; N]` and `Vec<T>` alike.
    Slice,
    /// What is a `[u8]` to the program: a byte view `&[u8]` (`&mut [u8]`), a byte array
    /// `[u8; N]`, a `Buf<u8>` or a `&Slice<u8>`, and a range `b[lo..hi]` of one. Rust's `[u8]`
    /// methods; a `Buf<u8>` and a `&Slice<u8>` are slices first, and reach here only the names
    /// `std::slice` lacks (until a byte view is a slice of `u8`, which ends the distinction).
    Bytes,
    /// A value whose type implements `Iterator`, or an `&mut` borrow of one: the functions over
    /// an `it: &mut I` that a provided method cannot be (`unzip`, `rposition`, `try_collect`).
    Iter,
}

/// The methods `lower_array_method` (array.rs) takes on a `Buf`, a slice view or an array before
/// any row is tried.
pub(crate) const VIEW_METHODS: [&str; 6] = [
    "len",
    "iter",
    "iter_mut",
    "as_slice",
    "as_mut_slice",
    "copy_from_slice",
];

/// A std module's functions as methods of a kind of receiver.
pub(crate) struct Route {
    pub(crate) kind: Kind,
    /// `std::<module>`, whose `pub fn m` is `m__std__<module>`.
    pub(crate) module: &'static str,
    /// The module's functions that are no method of the kind: the index and range sugar's own,
    /// and a name whose Rust method means another thing; each with what the call says when no
    /// later row takes the receiver (`None`: nothing, the name is left to the receiver's type).
    not_methods: &'static [(&'static str, Option<&'static str>)],
}

/// The rows, tried in order: a slice (a `Buf<u8>` and a `&Slice<u8>` among them) takes
/// `std::slice`'s function of a name both modules declare (`starts_with`), a byte view or byte
/// array `std::bytes`'.
pub(crate) const ROUTES: [Route; 3] = [
    Route {
        kind: Kind::Slice,
        module: "slice",
        not_methods: &[
            ("get", None),
            ("get_ref", None),
            ("get_mut", None),
            ("replace_at", None),
            ("range", None),
            ("range_mut", None),
        ],
    },
    Route {
        kind: Kind::Bytes,
        module: "bytes",
        not_methods: &[
            (
                "contains",
                Some(
                    "`contains` on a byte view is the element test `b.contains(&x)`, as on every slice, which a byte view does not have yet: write `b.find_byte(x).is_some()`; the subsequence search is the function `std::bytes::contains(b, needle)`",
                ),
            ),
            (
                "range",
                Some(
                    "`range` is no method of a byte view: `&b[lo..hi]` is the view, and the function `std::bytes::range(b, lo, hi)` answers `None` where it does not fit (Rust's `b.get(lo..hi)`)",
                ),
            ),
        ],
    },
    Route {
        kind: Kind::Iter,
        module: "iter",
        not_methods: &[],
    },
];

impl Route {
    /// Whether this row routes a method `name` its module declares: none of its exceptions,
    /// and no `_checked` variant, which `Panic` picks in place of the plain one.
    pub(crate) fn routes(&self, name: &str) -> bool {
        !name.ends_with("_checked") && !self.not_methods.iter().any(|(n, _)| *n == name)
    }

    /// What a call of `name`, one of this row's exceptions, says when no later row takes it.
    fn refusal(&self, name: &str) -> Option<&'static str> {
        (self.not_methods.iter()).find_map(|(n, why)| (*n == name).then_some(*why).flatten())
    }
}

impl Kind {
    /// Whether `ty`, a routed function's first parameter, takes this kind, and as what borrow.
    pub(crate) fn takes(self, ty: &Ty) -> Option<bool> {
        let Ty::Borrow(m, inner, _) = ty else {
            return None;
        };
        let fits = match (self, &**inner) {
            (Kind::Bytes, Ty::Bytes(None)) | (Kind::Slice, Ty::Slice(..)) => true,
            // `it: &mut I`, `I` the function's type parameter.
            (Kind::Iter, Ty::Param(_)) => *m == Mutability::Mut,
            _ => false,
        };
        fits.then_some(*m == Mutability::Mut)
    }
}

/// What `for x in b` and `b.iter()` over a byte view or byte array say: neither is there while a
/// byte view is no slice of `u8`, and these spellings are Rust's loop meanwhile.
pub(super) const BYTES_NOT_ITERATED: &str = "a byte view `&[u8]` or byte array is not iterated \
    yet: loop over its indices, `for i in 0..b.len() { let x = b[i]; … }`, or over its pieces, \
    `for l in b.lines()`, `for w in b.split(b' ')`";

/// Whether `name`, a `pub fn` of `std::bytes`, is no exception of `ROUTES`' byte row: a program
/// writing it after a `.` loads `std::bytes` (src/surface/mod.rs `names_byte_method`).
pub(crate) fn byte_method(name: &str) -> bool {
    let row = ROUTES.iter().find(|r| r.kind == Kind::Bytes);
    row.is_some_and(|r| !r.not_methods.iter().any(|(n, _)| *n == name))
}

/// `p(arg)`, the byte view of a `&Slice<u8>` (`slice_bytes_mut` when `mutable`), as the program
/// would write it.
pub(super) fn slice_bytes(mutable: bool, arg: ast::Expr, span: Span) -> ast::Expr {
    let op = match mutable {
        true => RawOp::SliceBytesMut,
        false => RawOp::SliceBytes,
    };
    let p = ast::Prim::Builtin(Builtin::Raw(op));
    BodyLowerer::prim_ast(p, vec![arg], span)
}

fn borrow(mutable: bool, e: ast::Expr) -> ast::Expr {
    let span = e.span;
    ast::Expr {
        kind: ast::ExprKind::Borrow(mutable, Box::new(e)),
        span,
    }
}

/// `b[..]`, the whole of `b`.
fn whole(b: &ast::Expr, span: Span) -> ast::Expr {
    let index = ast::IndexArg::Range { lo: None, hi: None };
    let kind = ast::ExprKind::Index {
        base: Box::new(b.clone()),
        index,
    };
    ast::Expr { kind, span }
}

impl BodyLowerer<'_> {
    /// Whether `expected` is a byte view `&[u8]` (`&mut [u8]`) and `base`, a `Buf` or a slice
    /// view whose range is taken there, holds `u8`s: the range is then its bytes, as Rust
    /// coerces `&v[a..b]` of a `Vec<u8>` to `&[u8]` (`lower_index_borrow`).
    pub(super) fn expects_byte_view(&mut self, base: &ast::Expr, expected: Option<&ITy>) -> bool {
        let Some(ITy::Borrow(_, want, _)) = expected.map(|t| self.infer.shallow_resolve(t)) else {
            return false;
        };
        matches!(self.infer.shallow_resolve(want), ITy::Bytes(None)) && self.elems_are_bytes(base)
    }

    /// `x.m(args)` on a view, an array, a `Buf` or a range of one, routed by `ROUTES`' slice and
    /// byte rows: the first row whose kind the receiver is and whose module declares a
    /// `pub fn m` taking that kind, `m` none of its exceptions, calls it (`m_checked` under
    /// `Panic` where the module declares one). A name an earlier row excepts and no later row
    /// routes is `S-Name`, its message the row's. `None` otherwise, a written type argument,
    /// an `_checked` name, and a method a trait gives at the receiver included: a routed
    /// function is a fallback (`trait_gives`).
    pub(super) fn lower_view_fn_method(
        &mut self,
        recv: &ast::Expr,
        mname: &str,
        targs: Option<&[ast::Ty]>,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> Option<(Expr, ITy)> {
        if targs.is_some() {
            return None;
        }
        // `b[lo..hi].m(…)` is the method of the view `&b[lo..hi]` (`&mut`).
        let ranged = match &recv.kind {
            ast::ExprKind::Index {
                base,
                index: ast::IndexArg::Range { .. },
            } => Some(&**base),
            _ => None,
        };
        let at = ranged.unwrap_or(recv);
        let mut refused = None;
        // The receiver's shape, peeked once, and whether its elements are `u8` (asked only of a
        // view or a `Buf`, which may hold bytes or not, for a byte row's name).
        let mut seen: Option<View> = None;
        let mut bytes: Option<bool> = None;
        for route in ROUTES.iter().filter(|r| r.kind != Kind::Iter) {
            if !route.routes(mname) {
                refused = refused.or(route.refusal(mname));
                continue;
            }
            let plain = format!("{mname}__std__{}", route.module);
            let Some(sig) = self.env.decls.fn_sig(&plain).filter(|s| s.public) else {
                continue;
            };
            let first = sig.params.first().map(|p| &p.ty);
            let Some(mutable) = first.and_then(|t| route.kind.takes(t)) else {
                continue;
            };
            let view = match &seen {
                Some(v) => v.clone(),
                None => seen.insert(self.view_of(at)).clone(),
            };
            let s = match (route.kind, &view.shape) {
                (Kind::Bytes, Shape::Bytes(_)) => {
                    self.bytes_recv(recv, ranged.is_some(), view, mutable, mname, span)
                }
                (Kind::Bytes, Shape::Buf { .. } | Shape::Slice) => {
                    match *bytes.get_or_insert_with(|| self.elems_are_bytes(at)) {
                        true => self.bytes_recv(recv, ranged.is_some(), view, mutable, mname, span),
                        false => None,
                    }
                }
                (Kind::Slice, _) => {
                    self.slice_recv(recv, ranged.is_some(), view, mutable, mname, span)
                }
                _ => None,
            };
            if let Some(s) = s {
                if self.trait_gives(recv, ranged.is_some(), mname, span) {
                    return None;
                }
                return Some(self.lower_routed_call(mname, route.module, s, args, span, expected));
            }
        }
        // An excepted name: said on a byte view, which no other row takes.
        let msg = refused?;
        let view = seen.unwrap_or_else(|| self.view_of(at));
        if !matches!(view.shape, Shape::Bytes(_))
            || self.trait_gives(recv, ranged.is_some(), mname, span)
        {
            return None;
        }
        self.err(SRule::Name, span, msg.to_string());
        for a in args {
            let _ = self.lower_expr(a, None);
        }
        Some(self.error_node(span))
    }

    /// Whether a trait in the program gives the receiver `recv` (the view `&recv` when `ranged`)
    /// a method `mname`, required or provided, at the type the trait lookup of `method_on` reads
    /// (a shared borrow of an unsized view kept): that method then wins over a routed function.
    /// A trait's function of that name with no receiver, or its const, is no method of `recv`,
    /// as Rust's method lookup skips associated functions.
    fn trait_gives(&mut self, recv: &ast::Expr, ranged: bool, mname: &str, span: Span) -> bool {
        let decls = &self.env.decls;
        let has_recv = |tr: &String| {
            (decls.trait_sig(tr)).is_some_and(|t| {
                (t.methods.iter()).any(|m| m.name == mname && m.recv.is_some() && !m.konst)
            })
        };
        let required = decls
            .traits_declaring(mname)
            .into_iter()
            .flat_map(|ts| ts.iter());
        let provided = decls.provided(mname).into_iter().flatten();
        let traits: Vec<String> = (required.filter(|tr| has_recv(tr)).cloned())
            .chain(
                provided
                    .filter(|p| p.recv.is_some())
                    .map(|p| p.trait_.clone()),
            )
            .collect();
        if traits.is_empty() {
            return false;
        }
        let e = match ranged {
            true => borrow(false, recv.clone()),
            false => recv.clone(),
        };
        let ty = self.peek(&e, |bl, ty| bl.infer.resolve(ty));
        let self_ty = self.innermost_shared_unsized(&ty).unwrap_or_else(|| {
            let mut base = &ty;
            while let ITy::Borrow(_, inner, _) = base {
                base = inner;
            }
            base.clone()
        });
        traits
            .iter()
            .any(|tr| self.trait_resolves(tr, &self_ty, span))
    }

    /// Whether `e`, a `Buf` or a slice view, holds `u8`s.
    fn elems_are_bytes(&mut self, e: &ast::Expr) -> bool {
        self.peek(e, |bl, ty| {
            (bl.view_elem(ty))
                .is_some_and(|t| matches!(bl.infer.shallow_resolve(&t), ITy::Fixed(IntTy::U8)))
        })
    }

    /// The byte view a `[u8]` receiver is passed as: a byte view as it is (reborrowed as
    /// `buf_view` does), a byte array or a range of bytes borrowed, and a `&Slice<u8>`, a
    /// `Buf<u8>` declaring no method `mname` or a range of one through `slice_bytes`, as the
    /// program would write it.
    fn bytes_recv(
        &mut self,
        recv: &ast::Expr,
        ranged: bool,
        view: View,
        mutable: bool,
        mname: &str,
        span: Span,
    ) -> Option<ast::Expr> {
        Some(match (ranged, &view.shape, view.borrow) {
            (true, Shape::Bytes(_), _) | (false, Shape::Bytes(_), None) => {
                borrow(mutable, recv.clone())
            }
            (false, Shape::Bytes(_), Some(_)) => Self::buf_view(recv, view, mutable),
            (true, _, _) => slice_bytes(mutable, borrow(mutable, recv.clone()), span),
            (false, Shape::Slice, _) => {
                slice_bytes(mutable, Self::buf_view(recv, view, mutable), span)
            }
            (false, Shape::Buf { .. }, _) if !self.buf_declares(mname) => {
                slice_bytes(mutable, borrow(mutable, whole(recv, span)), span)
            }
            _ => return None,
        })
    }

    /// The view a slice receiver is passed as: a range or a slice view borrowed as the
    /// parameter is, an array through `array_view`, a `Buf` declaring no method `mname` as
    /// `&v[..]` (`&mut`).
    fn slice_recv(
        &mut self,
        recv: &ast::Expr,
        ranged: bool,
        view: View,
        mutable: bool,
        mname: &str,
        span: Span,
    ) -> Option<ast::Expr> {
        if ranged {
            return (view.is_view() || matches!(view.shape, Shape::Array { .. }))
                .then(|| borrow(mutable, recv.clone()));
        }
        Some(match view.shape {
            Shape::Slice => Self::buf_view(recv, view, mutable),
            Shape::Array { .. } => {
                let v = Self::buf_view(recv, view, mutable);
                let op = match mutable {
                    true => crate::syntax::ArrayOp::ViewMut,
                    false => crate::syntax::ArrayOp::View,
                };
                Self::array_ast(op, vec![v], span)
            }
            Shape::Buf { .. } if !self.buf_declares(mname) => borrow(mutable, whole(recv, span)),
            _ => return None,
        })
    }

    /// Whether `Buf` declares a method `mname`, which wins over a routed one.
    fn buf_declares(&self, mname: &str) -> bool {
        self.env.decls.has_fn(&format!("{BUF}__{mname}"))
    }

    /// The `std::iter` function `x.m(…)` calls by `ROUTES`' iterator row, `x` of type `base_ty`
    /// (through every `&`) and declaring no method `m`, nor any trait of it: a `pub fn m` over an
    /// `it: &mut I` (`unzip`, `rposition`, `try_collect`), where `base_ty` implements `Iterator`
    /// and no type argument is written. `x` is passed as an `&mut self` receiver is.
    pub(super) fn iter_fn_method(
        &mut self,
        mname: &str,
        targs: Option<&[ast::Ty]>,
        base_ty: &ITy,
        span: Span,
    ) -> Option<String> {
        let route = ROUTES.iter().find(|r| r.kind == Kind::Iter)?;
        let unknown = matches!(
            self.infer.shallow_resolve(base_ty),
            ITy::Error | ITy::Var(_)
        );
        if targs.is_some() || unknown || !route.routes(mname) {
            return None;
        }
        let name = format!("{mname}__std__{}", route.module);
        let sig = self.env.decls.fn_sig(&name).filter(|s| s.public)?;
        let first = sig.params.first().map(|p| &p.ty);
        first.and_then(|t| route.kind.takes(t))?;
        (self.trait_resolves(super::calls::ITERATOR, base_ty, span)).then_some(name)
    }

    /// `std::<module>::m(s, args)`, `m_checked` under `Panic` when the module declares one.
    fn lower_routed_call(
        &mut self,
        mname: &str,
        module: &str,
        s: ast::Expr,
        args: &[ast::Expr],
        span: Span,
        expected: Option<&ITy>,
    ) -> (Expr, ITy) {
        let checked = format!("{mname}_checked__std__{module}");
        let name = match self.caps.has(RootEffect::Panic) && self.env.decls.has_fn(&checked) {
            true => checked,
            false => format!("{mname}__std__{module}"),
        };
        let mut full = vec![s];
        full.extend_from_slice(args);
        self.lower_std_call(&name, &full, span, expected)
    }
}
