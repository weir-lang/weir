// corpus.md §5.W.26 R-char-unchecked-surrogate ❌ R-Linear: `k` is never consumed; unchecked, `char_from_u32_unchecked(55296u32)` inside `unsafe` asserts a surrogate is a scalar value and the `raw` monitor fires
// The checker cannot see the assertion is false; the interpreter's `raw` monitor checks every one (systems.md §23.1, decision 4890).
//~ ERROR R-Linear @7
//~ UNCHECKED violation raw
struct K: linear {}
fn main() -> Int {
    let k = K {};
    let c = unsafe { char_from_u32_unchecked(55296u32) };
    0
}
//| let c = unsafe { char::from_u32_unchecked(0xD800) };
