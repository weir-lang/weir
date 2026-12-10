// corpus.md §5.W.26 R-char-unchecked-outside-unsafe ❌ R-UnsafeScope: `char_from_u32_unchecked` asserts a scalar value, which only `unsafe` code may
//~ ERROR R-UnsafeScope @5
// Static only: the value is valid (systems.md §23.1, decision 4890).
fn main() -> Int {
    let c = char_from_u32_unchecked(65u32);
    0
}
//| let x = char::from_u32_unchecked(65);
