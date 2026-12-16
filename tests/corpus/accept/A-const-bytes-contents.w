// corpus.md §5.W.16 A-const-bytes-contents ✅ W-Const: a `Array[4] u8` `const` with written contents

// The initialiser writes 7 at index 1 of a fresh buffer; the frozen value keeps the contents, and each use is a fresh copy holding them. Value 7.
//~ OUTCOME value 7
const B: Array[4] u8 = { let b = array_repeat(0u8, 4usize); let w = byte_put(array_view_mut(&mut b), 1, 7u8); b };
fn main() -> u8 { let b = B; match byte_get(array_view(&b), 1) { Some(v) => v, None => 0u8 } }
