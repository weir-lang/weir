// corpus.md §5.K.208 R-loan-field-stored-into-itself-through-a-struct ❌ R-Loan: `v1.p = v1.p` stores back what it read, and the loans that `v1` holds of `*a0.a.w` stay with it
// Found by breaking the self-hosted check: without what `replaces` (origin.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ ERROR R-Loan @14
//~ UNCHECKED outcome
struct P: forget { x: Int, y: Int }
struct W: forget { w: &mut P }
struct J: forget { a: W, p: &Int }
struct SS: forget { p: &Int, w: &mut Int, v: &mut Int }
fn gxm(x0: &mut P) -> &mut  Int { &mut x0.x }
fn f(a0: &mut J) -> Int {
    let v1 = SS { p: &*a0.p, w: &mut a0.a.w.y, v: gxm(&mut *a0.a.w) };
    let v11 = &a0.a.w.y;
    let v12 = W { w: &mut *a0.a.w };
    v1.p = v1.p;
    v11 = &*v1.p; 0}
fn main() -> Int { 0}
