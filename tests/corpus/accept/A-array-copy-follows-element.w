// corpus.md §5.W.25 A-array-copy-follows-element ✅ W-Move: an array is `copy` exactly when its element is, as in Rust: a copy of `Array[3] Int` leaves the original usable, and an array of a `copy` struct copies too (decision 4351)
// `ys` is a copy of `xs`; writing `ys` leaves `xs` unchanged (1); `qs` copies `ps`. Value `1 + 9 + 5 + 5` → 20.
//~ OUTCOME value 20
struct P: forget copy { x: Int }
fn main() -> Int {
    let xs = [1, 2, 3];
    let ys = xs;
    let e = array_mut(&mut ys, 0usize);
    *e = 9;
    let ps = [P { x: 5 }];
    let qs = ps;
    array_get(&xs, 0usize) +% array_get(&ys, 0usize) +% array_get(&ps, 0usize).x +% array_get(&qs, 0usize).x
}
