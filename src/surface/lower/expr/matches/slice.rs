//! A slice pattern's node (`pattern::Tree::Slice`, surface.md §5 "Patterns"): the view held in a
//! local, its length in another, the length tested, and each class's elements and rests read by
//! the proved built-ins whose entry facts the test entails, so no `Panic` is needed. A byte
//! view's length, rests and the bytes no binder takes are read by the byte built-ins.

use super::*;
use crate::surface::lower::pattern::{SliceLen, SliceStep};
use crate::syntax::{BytesOp, ProvedOp};

/// A branch of a slice node: its length test (`None` for the last when no default follows),
/// the class it reads (`None`: the default), and its subtree.
type Branch<'t> = (Option<(BinOp, usize)>, Option<SliceLen>, &'t pattern::Tree);

/// The view a slice node takes apart: what it is read as (a local holding it, or the
/// scrutinee's own place), its type, the surface name of the local holding its length, its
/// element type, and whether it is a byte view (`&[u8]`) and a `&mut` one.
struct SliceView {
    view: ast::Expr,
    view_ty: ITy,
    len: String,
    elem: ITy,
    bytes: bool,
    mutable: bool,
}

impl SliceView {
    /// The view as an argument: itself when shared, and a byte view to a byte built-in
    /// (`builtin`) always (one takes the `&mut` view itself, so the length fact names what
    /// `slice_mut` is given, as `w.len()` then `&mut w[2..n]` does); else reborrowed,
    /// `&mut *v` when `mutable`.
    fn arg(&self, mutable: bool, builtin: bool, span: Span) -> ast::Expr {
        let v = self.view.clone();
        if !self.mutable || self.bytes && builtin {
            return v;
        }
        let deref = ast::Expr {
            kind: ast::ExprKind::Unary(ast::UnOp::Deref, Box::new(v)),
            span,
        };
        ast::Expr {
            kind: ast::ExprKind::Borrow(mutable, Box::new(deref)),
            span,
        }
    }

    fn len(&self, span: Span) -> ast::Expr {
        BodyLowerer::name_ast(&self.len, span)
    }
}

/// `n` as a `usize` literal.
fn usize_ast(n: usize, span: Span) -> ast::Expr {
    ast::Expr {
        kind: ast::ExprKind::Int(n as u64, Some(IntTy::Usize)),
        span,
    }
}

/// `len - m`, proved: a class's length is at least `m`.
fn minus(len: ast::Expr, m: u32, span: Span) -> ast::Expr {
    if m == 0 {
        return len;
    }
    let sub = ast::Prim::Builtin(Builtin::Proved(ProvedOp::Sub));
    BodyLowerer::prim_ast(sub, vec![len, usize_ast(m as usize, span)], span)
}

impl BodyLowerer<'_> {
    /// The slice at `occ` by its length: `let __pV = <view>; let __pL = <its length>;`, then
    /// `if __pL >= L { var } else if __pL == n { case n } … else { default }`, the cases
    /// longest first, the last test dropped when no default follows (the shortest case, length
    /// 0, or a `var` from 0). Each branch's facts are what its elements need: `__pL >= L` or
    /// `__pL == n` bounds every index the class reads. Where the slice is the scrutinee, a place
    /// matched by value, its length and elements are read from that place, with no `__pV`: the
    /// arms' facts then name it (`[_, _, ..] => w[w.len() - 1]` needs no `Panic`), as a fact on
    /// a copy of the view does not.
    pub(super) fn emit_slice(
        &mut self,
        occ: &Occ,
        span: Span,
        (cases, var, default): pattern::SliceCases<'_>,
        em: &mut MatchEmit<'_>,
    ) -> (Expr, ITy) {
        let Some((view_e, view_ty, elem, bytes, mutable)) = self.slice_view(occ, span, em) else {
            return self.error_node(span);
        };
        self.push_scope();
        let usize_ty = ITy::Fixed(IntTy::Usize);
        let mut stmts = Vec::new();
        let mut bind = |s: &mut Self, name: &str, ty: ITy, init: Expr| {
            let name = s.bind_local(name, None, ty);
            stmts.push(Stmt::Let {
                name,
                ty: None,
                ty_span: Span::default(),
                init,
                span,
            });
        };
        // The place is read only where no guard has run: one may have assigned it. A `&mut`
        // scrutinee's reborrow, held at the root, is then unused unless a binder takes it whole.
        // A `&mut` view's part bound in an arm is borrowed there, so where a guard runs before
        // one (`[_, ..] if { w = o; … } => …, [_, b, ..] => …`) the view is the reborrow.
        let past_guard = mutable
            && (cases.iter().map(|(_, t)| t))
                .chain(var.map(|v| &*v.1))
                .chain(default)
                .any(|t| pattern::binds_past_guard(t, occ));
        let at_place = occ.is_empty() && !em.after_guard && !past_guard;
        let view = match at_place && place_path(em.scrutinee) {
            true => em.scrutinee.clone(),
            false => {
                let name = self.fresh_p();
                bind(self, &name, view_ty.clone(), view_e);
                Self::name_ast(&name, span)
            }
        };
        let sv = SliceView {
            view,
            view_ty,
            len: self.fresh_p(),
            elem,
            bytes,
            mutable,
        };
        let len_ast = match bytes {
            true => Self::prim_ast(
                ast::Prim::Proved(Builtin::Bytes(BytesOp::Len)),
                vec![sv.arg(false, true, span)],
                span,
            ),
            false => ast::Expr {
                kind: ast::ExprKind::Field(
                    Box::new(sv.view.clone()),
                    ast::Ident {
                        name: "len".to_string(),
                        span,
                    },
                ),
                span,
            },
        };
        let (len_e, _) = self.lower_sugar(&len_ast, Some(&usize_ty));
        bind(self, &sv.len, usize_ty, len_e);
        let mut branches: Vec<Branch<'_>> = Vec::new();
        if let Some((len, t)) = var {
            branches.push((Some((BinOp::Ge, len.arity())), Some(*len), t));
        }
        for (n, t) in cases.iter().rev() {
            branches.push((Some((BinOp::Eq, *n)), Some(SliceLen::Exactly(*n)), t));
        }
        match default {
            Some(d) => branches.push((None, None, d)),
            None => branches.last_mut().expect("a class holds length 0").0 = None,
        }
        let mut joined = None;
        let mut arms = Vec::new();
        for (test, class, t) in branches {
            let (e, ty) = match class {
                Some(class) => self.emit_slice_class(occ, (class, span), t, &sv, em),
                None => self.emit_tree(t, em),
            };
            self.join_arm(&mut joined, ty);
            let cond = test.map(|(op, n)| {
                let n_e = self.lower_sugar(&sv.len(span), None).0;
                let lit = self.mk(ExprKind::Int(n as i64), span, ITy::Fixed(IntTy::Usize));
                self.mk(
                    ExprKind::Binary(op, Box::new(n_e), Box::new(lit)),
                    span,
                    ITy::Bool,
                )
            });
            arms.push((cond, e));
        }
        let ty = joined.unwrap_or(ITy::Never);
        let (_, mut acc) = arms.pop().expect("a branch");
        for (cond, e) in arms.into_iter().rev() {
            let cond = cond.expect("a test before the last branch");
            let then_b = self.mk_block(Vec::new(), Some(Box::new(e)), span, span);
            let else_b = self.mk_block(Vec::new(), Some(Box::new(acc)), span, span);
            acc = self.mk(
                ExprKind::If(Box::new(cond), then_b, else_b),
                span,
                ty.clone(),
            );
        }
        self.pop_scope();
        let block = self.mk_block(stmts, Some(Box::new(acc)), span, span);
        self.typed(ExprKind::Block(block), span, ty)
    }

    /// The view the slice at `occ` is, as a value of type `&[T]` (`&mut [T]`, `&[u8]`, …): the
    /// value there, or, where the `match` borrows it, a borrow of the
    /// place; with its type, element type, and whether it is a byte view and a `&mut` one.
    /// `None`, reported, at a value of another type.
    fn slice_view(
        &mut self,
        occ: &Occ,
        span: Span,
        em: &MatchEmit<'_>,
    ) -> Option<(Expr, ITy, ITy, bool, bool)> {
        let ty = self.infer.shallow_resolve(&em.occs[occ].ty).clone();
        let unsized_view = |s: &Self, t: &ITy| match s.infer.shallow_resolve(t) {
            ITy::Slice(e) => Some(((**e).clone(), s.infer.shallow_resolve(e).is_u8())),
            _ => None,
        };
        if let Some(m) = em.lent(occ)
            && let Some((elem, bytes)) = unsized_view(self, &ty)
        {
            let place = self.occ_value(occ, span, em);
            let view_ty = ITy::Borrow(m, Box::new(ty), None);
            let view = self.mk(ExprKind::Borrow(m, Box::new(place)), span, view_ty.clone());
            return Some((view, view_ty, elem, bytes, m.is_mut()));
        }
        if let ITy::Borrow(m, inner, _) = &ty
            && let Some((elem, bytes)) = unsized_view(self, inner)
        {
            // A `&mut` view a part holds is bound as it is: a `let` of a `&mut` place reborrows.
            let view = self.occ_value(occ, span, em);
            return Some((view, ty.clone(), elem, bytes, m.is_mut()));
        }
        let shown = self.infer.resolve(&ty);
        let msg = match pattern_core(&shown) {
            ITy::Error => return None,
            ITy::Var(_) => "the type a slice pattern matches is not known here: annotate the \
                            scrutinee where it is bound, `let w: &[u8] = …;` or a closure's \
                            parameter `|w: &[u8]|`"
                .to_string(),
            ITy::Named(n, ..) if n == super::super::types::BUF => format!(
                "a slice pattern where `{shown}` is matched: match a view of it, \
                 `match &v[..] {{ [first, ..] => … }}`"
            ),
            _ => format!("a slice pattern where `{shown}` is matched"),
        };
        self.err(SRule::Type, span, msg);
        None
    }

    /// One class of the slice at `occ` (`len`): a block that holds, in a local each, every
    /// element and rest `then` reads (`index_ref`/`index_mut` of `std::slice`, or for a byte no
    /// binder takes `byte_at`, at an
    /// index from the start or `__pL - j` from the end; `range`/`range_mut`, or `slice`/
    /// `slice_mut`, from `k` to the length less `m`, or a segment's bounds, each counted from
    /// the start or from the end), each element reached as a borrowing
    /// `match` reaches one, then `then`. Of a `&mut` view, whose borrows of two arms may overlap
    /// (`[x, ..]` and `[.., r @ ..]`), a part only binders read is borrowed where each binds it
    /// (`MatchEmit::lazy`), and a tested `copy` element is read by value through a shared
    /// reborrow, so no borrow outlives the arm that takes it.
    fn emit_slice_class(
        &mut self,
        occ: &Occ,
        (len, span): (SliceLen, Span),
        then: &pattern::Tree,
        sv: &SliceView,
        em: &mut MatchEmit<'_>,
    ) -> (Expr, ITy) {
        let lend = if sv.mutable {
            Mutability::Mut
        } else {
            Mutability::Shared
        };
        let tested = pattern::steps_below(then, occ, false);
        let copy_elem = self.ity_is_copy(&sv.elem);
        self.push_scope();
        let mut stmts = Vec::new();
        let mut children = Vec::new();
        // A `&mut` view's element with a binder below it is borrowed `&mut` for that binder:
        // when the binders are fields of a `copy` element (`(a, _)`, `P { x, .. }`), each in
        // the arm that binds it, through the element's `get_mut` (`MatchEmit::lazy`), the
        // tests reading a copy; else (`Some(x)`, `[a, _]`) where the class is read, its
        // binders borrowing through it, as is a tested non-`copy` element. These come last,
        // after the shared reads of the others.
        let mut steps: Vec<(u32, Occ, bool, bool)> = pattern::steps_below(then, occ, true)
            .into_iter()
            .map(|step| {
                let mut child = occ.clone();
                child.push(step);
                let elem = SliceStep::of(step).is_elem();
                let eager = sv.mutable
                    && elem
                    && ((pattern::binds_under(then, &child)
                        && !(copy_elem && pattern::binds_through_fields(then, &child)))
                        || (tested.contains(&step) && !copy_elem));
                // A byte only tested is read by value; one a binder takes is borrowed (`&u8`).
                let byte = sv.bytes && elem && !pattern::binds_at(then, &child);
                (step, child, eager && !byte, byte)
            })
            .collect();
        steps.sort_by_key(|&(_, _, eager, _)| eager);
        // A `&mut` byte view's views, where a segment is among them, are `std::slice`'s ranges,
        // each borrowing only its elements: `slice_mut` lends the whole view, so a second view
        // would end the first's loan (`[a @ ..[4], .., c @ ..[2]]` writing `a` after `c`).
        let segment =
            |s: u32| matches!(SliceStep::of(s), SliceStep::Front(..) | SliceStep::Back(..));
        let byte_views = sv.bytes && !(sv.mutable && steps.iter().any(|(s, ..)| segment(*s)));
        for (step, child, eager, byte) in steps {
            let index = match SliceStep::of(step) {
                SliceStep::Elem(i) => Some(usize_ast(i as usize, span)),
                SliceStep::FromEnd(j) => Some(minus(sv.len(span), j, span)),
                SliceStep::Rest(..) | SliceStep::Front(..) | SliceStep::Back(..) => None,
            };
            let elem_call = |f: &'static str, mutable: bool, index: ast::Expr| {
                Self::prim_ast(
                    ast::Prim::Std(f),
                    vec![sv.arg(mutable, false, span), index],
                    span,
                )
            };
            // The part's expression, its type (`None`: the expression's), its borrow, and the
            // expressions each binder borrows it by afresh, and a guard sees it by (a `&mut`
            // view's).
            let (init, state_ty, lent, lazy) = match (SliceStep::of(step), index) {
                (_, Some(index)) if byte => {
                    let at = ast::Prim::Proved(Builtin::Bytes(BytesOp::At));
                    let e = Self::prim_ast(at, vec![sv.arg(false, true, span), index], span);
                    (Some(e), Some(sv.elem.clone()), None, None)
                }
                (_, Some(index)) if !sv.mutable => {
                    let e = elem_call("index_ref__std__slice", false, index);
                    (Some(e), Some(sv.elem.clone()), Some(lend), None)
                }
                (_, Some(index)) if !eager => {
                    let value = (tested.contains(&step))
                        .then(|| elem_call("index__std__slice", false, index.clone()));
                    let lent = value.is_none().then_some(lend);
                    let shared = elem_call("index_ref__std__slice", false, index.clone());
                    let e = elem_call("index_mut__std__slice", true, index);
                    (value, Some(sv.elem.clone()), lent, Some((e, shared)))
                }
                (_, Some(index)) => {
                    let e = elem_call("index_mut__std__slice", true, index);
                    (Some(e), Some(sv.elem.clone()), Some(lend), None)
                }
                (view, None) => {
                    // An index `j` from the end: under the class's length when it is exact.
                    let from_end = |j: u32| match len {
                        SliceLen::Exactly(n) => usize_ast(n - j as usize, span),
                        SliceLen::AtLeast(..) => minus(sv.len(span), j, span),
                    };
                    let (lo, hi) = match view {
                        SliceStep::Rest(k, m) => (usize_ast(k as usize, span), from_end(m)),
                        SliceStep::Front(lo, hi) => {
                            (usize_ast(lo as usize, span), usize_ast(hi as usize, span))
                        }
                        SliceStep::Back(j, e) => (from_end(j), from_end(e)),
                        SliceStep::Elem(_) | SliceStep::FromEnd(_) => {
                            unreachable!("an element step has an index")
                        }
                    };
                    let call = |mutable: bool| {
                        let callee = match (byte_views, mutable) {
                            (true, false) => ast::Prim::Proved(Builtin::Bytes(BytesOp::Slice)),
                            (true, true) => ast::Prim::Proved(Builtin::Bytes(BytesOp::SliceMut)),
                            (false, false) => ast::Prim::Std("range__std__slice"),
                            (false, true) => ast::Prim::Std("range_mut__std__slice"),
                        };
                        let args = vec![sv.arg(mutable, byte_views, span), lo.clone(), hi.clone()];
                        Self::prim_ast(callee, args, span)
                    };
                    match sv.mutable {
                        true => {
                            let lazy = (call(true), call(false));
                            (None, Some(sv.view_ty.clone()), None, Some(lazy))
                        }
                        false => (Some(call(false)), None, None, None),
                    }
                }
            };
            let local = match init {
                Some(init) => {
                    let (init, ity) = self.lower_sugar(&init, None);
                    let name = self.fresh_p();
                    let name = self.bind_local(&name, None, ity.clone());
                    stmts.push(Stmt::Let {
                        name: name.clone(),
                        ty: None,
                        ty_span: Span::default(),
                        init,
                        span,
                    });
                    Some((name, ity))
                }
                None => None,
            };
            let ty = match (state_ty, &local) {
                (Some(t), _) => t,
                (None, Some((_, t))) => t.clone(),
                (None, None) => unreachable!("a lazy part has a type"),
            };
            let state = OccState {
                ty,
                local: local.map(|(name, _)| name),
                field: None,
                in_place: false,
                rebuilt: None,
                lent,
            };
            if lent.is_none() {
                em.owned.insert(child.clone());
            }
            if let Some(e) = lazy {
                em.lazy.insert(child.clone(), e);
            }
            em.occs.insert(child.clone(), state);
            children.push(child);
        }
        let (body, ty) = self.emit_tree(then, em);
        for c in &children {
            em.occs.remove(c);
            em.owned.remove(c);
            em.lazy.remove(c);
        }
        self.pop_scope();
        let block = self.mk_block(stmts, Some(Box::new(body)), span, span);
        self.typed(ExprKind::Block(block), span, ty)
    }
}

/// Whether `e` is a local or a field path from one: a place read again as it was.
fn place_path(e: &ast::Expr) -> bool {
    match &e.kind {
        ast::ExprKind::Name(_) => true,
        ast::ExprKind::Field(base, _) => place_path(base),
        _ => false,
    }
}

/// `ty` through every borrow.
fn pattern_core(mut ty: &ITy) -> &ITy {
    while let ITy::Borrow(_, inner, _) = ty {
        ty = inner;
    }
    ty
}
