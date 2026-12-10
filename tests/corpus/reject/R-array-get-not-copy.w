// corpus.md §5.W.25 R-array-get-not-copy ❌ W-Type, W-Move: `array_get` copies the element, so it needs a `copy` element; no form moves an element out of an array (Rust E0508), and a dereference of an element borrow is a move out of a reference (decision 4352)
// `S` is not `copy`: `array_get` of it is W-Type (borrow it with `array_ref`), and `*r` moves out of the element borrow `r` (W-Move). Taking an element out is swapping it with `array_replace`.
//~ ERROR W-Type @8
//~ ERROR W-Move @10
struct S: forget { v: Int }
fn main() -> Int {
    let xs = [S { v: 1 }, S { v: 2 }];
    let s = array_get(&xs, 0usize);
    let r = array_ref(&xs, 1usize);
    let t = *r;
    s.v +% t.v
}
