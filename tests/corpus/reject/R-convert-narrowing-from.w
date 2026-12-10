// corpus.md §5.W R-convert-narrowing-from ❌ R-Convert
// `from<S, D>` accepts only conversions where every value of `S` fits in `D` on every supported target (R-Convert); narrowing `u32 -> u8` is rejected.
//~ ERROR R-Convert @5
fn main() -> u8 {
    from<u32, u8>(42u32)
}
//| u8::from(42u32)
