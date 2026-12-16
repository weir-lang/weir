// corpus.md §5.S.2 R-frozen-array-elem-relent-after-field-write ❌ R-Loan: an element borrow of `a[1]` is read after a field of `a[0]` was written and `a` was lent again; the loan is of `a`, but the element read was never written
// `array_mut(&mut a, 0usize)` ends `e1`'s loan of `a` (R-Loan). Unchecked, `e1` lends `a`'s elements one by one at `a`'s latest write before it (`Obj::lent`); the write of `(*m).f` stamps `a[0]`'s `P` and `a` whole but no element of `a`, and the second `array_ref` keeps that floor, so `a[1]`, unwritten, reads as before `e1` was taken: the run ends `value 4`. Were a later lend to raise the floor to `a`'s latest write, the read through `e1` would be a frozen-referent hit on an element no one wrote.
//~ ERROR R-Loan @12
//~ UNCHECKED outcome
struct P: forget { f: Int }
fn main() -> Int {
    let a = [P { f: 1 }, P { f: 2 }];
    let e1 = array_ref(&a, 1usize);
    let m = array_mut(&mut a, 0usize);
    (*m).f = 5;
    let e2 = array_ref(&a, 1usize);
    (*e1).f +% (*e2).f
}
