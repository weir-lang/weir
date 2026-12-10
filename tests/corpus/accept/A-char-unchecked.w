// corpus.md §5.W.26 A-char-unchecked ✅ R-UnsafeScope: inside `unsafe`, `char_from_u32_unchecked` asserts its `u32` is a scalar value and makes that `char` with no test
// 955 is `'λ'`, 1114111 `'\u{10FFFF}'`; the `raw` monitor checks both and passes them. Value 3 (systems.md §23.1, decision 4890).
//~ OUTCOME value 3
fn flag(b: Bool, k: Int) -> Int { if b { k } else { 0 } }
fn main() -> Int {
    let a = unsafe { char_from_u32_unchecked(955u32) };
    let b = unsafe { char_from_u32_unchecked(1114111u32) };
    flag(a == 'λ', 1) +% flag(b == '\u{10FFFF}', 2)
}
//| let a = unsafe { char::from_u32_unchecked(955) };
