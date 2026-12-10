// corpus.md §5.W.16 A-const-bytes-contents ✅ W-Const: a `Bytes[4]` `const` with written contents

// The initialiser writes 7 at index 1 of a fresh buffer; the frozen value keeps the contents, and each use is a fresh copy holding them. Value 7.
//~ OUTCOME value 7
const B: Bytes[4] = { let b = bytes_new(4usize); let w = byte_put(&mut b, 1, 7u8); b };
fn main() -> u8 { let b = B; match byte_get(&b, 1) { Some(v) => v, None => 0u8 } }
