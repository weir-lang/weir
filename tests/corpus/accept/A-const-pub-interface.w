// corpus.md §5.W.16 A-const-pub-interface ✅ R-Interface: a `pub const` is in the interface with its value

// `weir interface` prints `pub const LIMIT: u32 = 21`, the value and not the initialiser, because readers' checks read the value. Value 21.
//~ OUTCOME value 21
pub const LIMIT: u32 = 3u32 *% 7u32;
pub fn limit() -> u32 { LIMIT }
fn main() -> u32 { limit() }
//| pub const LIMIT: u32 = 3 * 7;
//| pub fn limit() -> u32 { LIMIT }
//| fn main() -> u32 { limit() }
