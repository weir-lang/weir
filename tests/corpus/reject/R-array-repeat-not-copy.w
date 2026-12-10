// corpus.md §5.W.25 R-array-repeat-not-copy ❌ W-Type: `array_repeat(x, n)` copies `x` into each element, so `x` must be `copy`; an array of a non-`copy` element is written element by element (decision 4350)
// `S` is `forget` but not `copy`.
//~ ERROR W-Type @6
struct S: forget { v: Int }
fn main() -> Int {
    let xs = array_repeat(S { v: 1 }, 3usize);
    let r = array_ref(&xs, 0usize);
    (*r).v
}
