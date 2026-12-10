// corpus.md §5.W.14 R-int-convert-narrowing ❌ R-Convert
// `from<Int, u8>` is refused: `Int` does not fit in `u8` on every supported target (decision 445). `try_from`, `wrap` and `sat` are the explicit forms.
//~ ERROR R-Convert @5
fn main() -> u8 {
    from<Int, u8>(42)
}
