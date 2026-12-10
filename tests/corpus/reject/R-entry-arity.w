// corpus.md §5.K.28 R-entry-arity ❌ W-Arity
// `g` takes two arguments, so the call with one is refused before its `requires` is read.
//~ ERROR W-Arity @8
fn g(i: u32, j: u32) -> u32 requires i < j {
    i
}
fn main() -> u32 {
    g(1u32)
}
