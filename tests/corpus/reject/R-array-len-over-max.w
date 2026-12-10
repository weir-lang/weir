// corpus.md §5.W.25 R-array-len-over-max ❌ W-Type: an array's length is at most `BYTES_MAX` (2²⁰) elements, in its type and in `array_repeat`'s length (decision 4350)
// `Array[1048577] u8` is one element past the bound, and so is `array_repeat`'s length; `Array[1048576] u8`, at the bound, is well-formed.
//~ ERROR W-Type @5
//~ ERROR W-Type @7
fn first(a: &Array[1048577] u8) -> u8 { array_get(a, 0usize) }
fn main() -> Int {
    let xs = array_repeat(0u8, 1048577usize);
    let ys: Array[1048576] u8 = array_repeat(0u8, 1048576usize);
    0
}
