// corpus.md §5.W.25 A-array-core-main-value ✅ R-Array: `main` may return an array; the run shows it as `[v0, v1, …]`, each element as the run shows that value, an array element as an array
// Native code prints an array of scalars, `Str` or opaque values the same way (tests/native/arrays.rs) and leaves an array of arrays or of enums outside its slice.
//~ OUTCOME value [[1, -2, 3], [7, 7, 7]]
fn main() -> Array[2] Array[3] i32 {
    [[1i32, 0i32 -% 2i32, 3i32], array_repeat(7i32, 3usize)]
}
