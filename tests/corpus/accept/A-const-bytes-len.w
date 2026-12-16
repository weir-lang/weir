// corpus.md §5.W.16 A-const-bytes-len ✅ R-Bytes, W-Const: `Array[N] u8` sized by a `usize` `const`

// `const N: usize = 1024usize` sizes a buffer: `Array[N] u8` is `Array[1024] u8` once `N` is evaluated, and `array_repeat(0u8, N)` takes the `const` as it takes a literal (W-Const clause 3). Value 1024.
//~ OUTCOME value 1024
const N: usize = 1024usize;
fn main() -> usize { let b: Array[N] u8 = array_repeat(0u8, N); bytes_len(array_view(&b)) }
//| const N: usize = 1024;
//| fn main() -> usize { let b = [0u8; N]; b.len() }
