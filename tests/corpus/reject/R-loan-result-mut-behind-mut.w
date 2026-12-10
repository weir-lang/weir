// corpus.md §5.S.2 R-loan-result-mut-behind-mut ❌ R-Loan: a call's `&mut` result lends what the `&mut` its exclusive argument's referent holds points to, so a write through it ends a shared loan of that storage taken after the call (decision 5377)
// `get(&mut m)` returns an `&mut` to `x`, the referent of the `&mut` in `m`; `w` borrows `x` after it. The result's loan was a place in `m`'s storage at an unknown path, which no loan of `x` meets, so the write through `p` left `w` live. Run unchecked, `*w` reads the 5 written under a shared borrow, which frozen-referent observes, in Kernel W's semantics as in the interpreter (decision 6510). R-loan-result-mut-behind-mut-box frees a box there instead. A lending cursor's item is this result: `for x in b.iter_mut()` over a `Buf`, a `Deque` or a `HashMap` (R-surface-iter-mut-item-write-under-borrow).
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
fn get(r: &mut &mut Int) -> &mut Int { &mut **r }
fn main() -> Int {
    let x = 1;
    let m = &mut x;
    let p = get(&mut m);
    let w = &x;
    *p = 5;
    *w
}
