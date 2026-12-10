// corpus.md §5.W.3 A-ensures-payload-two-variants ✅ R-EnsureFact: `read` declares `Ok(n) => n <= b.len` and `Err(e) => e < 4`; each return owes only the atom of the variant it constructs, and each arm of the caller's `match` gets its own
// Two guards on two variants are two payload facts of one call, each assumed only in the arm of its variant.
//~ OUTCOME value 4
use std::slice::{get as slice_get};
fn read(b: &Slice[_] u8, want: usize) -> Result<usize, usize> ensures Ok(n) => n <= b.len, Err(e) => e < 4 {
    if want <= b.len { Ok<usize, usize>(want) } else { Err<usize, usize>(3usize) }
}
fn main() -> u8 {
    let a = array_repeat(1u8, 4usize);
    let s = array_view(&a);
    let t = [10u8, 20u8, 30u8, 3u8];
    let x = match read(s, 2usize) {
        Ok(n) => if 0usize < n { slice_get<u8>(s, sub_proved(n, 1usize)) } else { 0u8 },
        Err(e) => array_get(&t, e),
    };
    let y = match read(s, 9usize) {
        Ok(n) => if 0usize < n { slice_get<u8>(s, sub_proved(n, 1usize)) } else { 0u8 },
        Err(e) => array_get(&t, e),
    };
    x +% y
}
