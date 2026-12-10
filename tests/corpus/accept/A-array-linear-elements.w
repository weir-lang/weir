// corpus.md §5.W.25 A-array-linear-elements ✅ R-Linear: an array of `linear` elements is `linear`: elements are swapped out with `array_replace` and borrowed in place, and the array is consumed whole (decision 4350)
// `old` is the element `L { v: 1 }`, consumed by `take`; element 0 becomes 10, then 11 through `array_mut`; element 1 reads 2. `n + s + u - 8` = `1 + 2 + 11 - 8` → value 6.
//~ OUTCOME value 6
struct L: linear { v: Int }
fn take(x: L) -> Int { let n = x.v; discard x; n }
fn main() -> Int {
    let a = [L { v: 1 }, L { v: 2 }];
    let old = array_replace(&mut a, 0usize, L { v: 10 });
    let r = array_ref(&a, 1usize);
    let s = (*r).v;
    let n = take(old);
    let m = array_mut(&mut a, 0usize);
    (*m).v = (*m).v +% 1;
    let t = array_ref(&a, 0usize);
    let u = (*t).v;
    discard a;
    n +% s +% u -% 8
}
