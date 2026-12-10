// corpus.md §5.W.25 R-array-len-not-const ❌ W-Type, W-Const: an array's length is a literal or a `usize` `const`, never a run-time value or a length parameter: const generics and lengths from `size_of` of a type parameter are deferred (decision 4353)
// `Array[N] Int` with no `const N` is W-Const (code over any length takes a view, `&Slice[_] Int`); `array_repeat(0, n)` with `n` a local is W-Type.
//~ ERROR W-Const @5
//~ ERROR W-Type @8
fn sum(a: &Array[N] Int) -> Int { 0 }
fn main() -> Int {
    let n = 4usize;
    let xs = array_repeat(0, n);
    0
}
