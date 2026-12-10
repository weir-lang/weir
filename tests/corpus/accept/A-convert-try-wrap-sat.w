// corpus.md §5.W A-convert-try-wrap-sat ✅ R-Convert
// `from` (including `u32 -> usize` and `usize -> u64`), `try_from` returning `Option<D>`, `wrap` (low bits, two's complement) and `sat` (clamped) convert without performing effects.
//~ OUTCOME value 259
pub fn convert_all(x: u16) -> u64 {
    let fits = match try_from<u16, u8>(x) {
        Some(b) => from<u8, u32>(b),
        None => from<u8, u32>(sat<u16, u8>(x)),
    };
    let wrapped = from<u8, u32>(wrap<u16, u8>(x));
    let wide: usize = from<u32, usize>(fits +% wrapped);
    from<usize, u64>(wide)
}
fn main() -> u64 {
    convert_all(260u16)
}
