// corpus.md §5.W.16 A-const-in-const ✅ W-Const: one `const`'s initialiser reads another

// `REPLY`'s initialiser reads `HEAD`, so `HEAD` is evaluated first (W-Const clause 2 orders them); `REPLY` sizes a buffer. Value 1024 + 3328 = 4352.
//~ OUTCOME value 4352
const HEAD: usize = 1024usize;
const REPLY: usize = HEAD +% 3328usize;
fn main() -> usize { let b: Array[REPLY] u8 = array_repeat(0u8, REPLY); bytes_len(array_view(&b)) }
//| const HEAD: usize = 1024;
//| const REPLY: usize = HEAD + 3328;
//| fn main() -> usize { let b = [0u8; REPLY]; b.len() }
