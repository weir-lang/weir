// corpus.md §5.S R-footprint-box-field-loan ❌ R-Loan: a callee whose footprint writes a field behind a box ends a shared loan of that field (decision 3910)
// `set`'s footprint is `{b.x}`, and `p` borrows `w.b.x`, behind the box `w.b`. The loan's path steps into the box (`b.*.x`) and the footprint's does not, so before decision 3910 the two never met: the call left `p`'s loan live, and run unchecked `*p` reads the 1 `set` wrote under a shared borrow.
//~ ERROR R-Loan @11
struct P: forget { x: Int }
struct W: forget { b: Box[home] P }
fn set(w: &mut W) -> Unit { w.b.x = 1 }
fn main[al: Alloc]() -> Int {
    let w = W { b: new[al] P { x: 0 } };
    let p = &w.b.x;
    set(&mut w);
    let n = *p;
    forget w;
    n
}
