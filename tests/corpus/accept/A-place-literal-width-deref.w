// corpus.md §5.K.33 A-place-literal-width-deref ✅ R-IntLit: a literal stored through a `Box` or a field `&mut` takes the place's width
// (kills `src/check/places.rs:62:13: delete match arm Cow::Borrowed(Ty::Boxed(_, u)) in PurePlace<'c>::deref`, `src/check/places.rs:66:13: delete match arm Cow::Owned(Ty::Borrow(Mutability::Mut, u, _) | Ty::RRef(_, u) | Ty::Rc(_, u)) in PurePlace<'c>::deref`) `b.n = 5` reads `b: Box[_] T` through its box and `w.m.n = 7` reads the field `m: &mut T` through its borrow, so both places are `usize` and the literals take that width. Value 12.
//~ OUTCOME value 12
struct T: forget { n: usize }
struct W: forget { m: &mut T }
fn main[al: Alloc, fr: Free]() -> usize {
    let b = new[al] T { n: 1usize };
    b.n = 5;
    let t = T { n: 2usize };
    let w = W { m: &mut t };
    w.m.n = 7;
    let v = b.n +% t.n;
    destroy b;
    v
}
