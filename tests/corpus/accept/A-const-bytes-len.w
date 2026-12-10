// corpus.md §5.W.16 A-const-bytes-len ✅ R-Bytes, W-Const: `Bytes[N]` sized by a `usize` `const`

// `const N: usize = 1024usize` sizes a buffer: `Bytes[N]` is `Bytes[1024]` once `N` is evaluated, and `bytes_new(N)` takes the `const` as it takes a literal (W-Const clause 3). Value 1024.
//~ OUTCOME value 1024
const N: usize = 1024usize;
fn main() -> usize { let b: Bytes[N] = bytes_new(N); bytes_len(&b) }
//| const N: usize = 1024;
//| fn main() -> usize { let b = [0u8; N]; b.len() }
