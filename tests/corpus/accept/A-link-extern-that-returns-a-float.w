// corpus.md §5.K.208 A-link-extern-that-returns-a-float ✅ W-Link: an `extern "C"` function that takes and returns `f64` (value 0)
// Found by breaking the self-hosted check: with a mutant of `returns` (ctypes.weir) it told otherwise, and no case of a bounded pass showed it.
//~ OUTCOME value 0
extern "C" fn twice(x: f64) -> f64 with {} link "weirffi_twice" { fadd(x, x) }
fn main() -> Int {
    let f = from<u8, Int>( 0); 0}
