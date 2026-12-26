// corpus.md §5.K.208 R-type-of-an-array-operand-that-is-no-borrow-of-the-kind-asked ❌ W-Type: `array_get` copies an element that is not `copy`, `array_ref` is given an `&mut` that is not lent again, and `array_mut` a `&`
// Found by breaking the self-hosted check: with a mutant of `element_of` (builtin.weir) it told otherwise, and no other case showed it.
//~ ERROR W-Type @10
//~ ERROR W-Type @12
//~ ERROR W-Type @14
//~ UNCHECKED violation object-liveness
struct P: forget { v: Int }
fn main() -> Int {
    let a = [P { v: 1 }, P { v: 2 }];
    let b = array_get(&a, 0usize);
    let m = &mut a;
    let r = array_ref(m, 0usize);
    let q = array_ref(&*m, 0usize);
    let w = array_mut(&a, 0usize);
    let u = array_mut(&mut a, 0usize);
    let o = array_replace(&mut a, 0usize, P { v: 3 });
    0
}
