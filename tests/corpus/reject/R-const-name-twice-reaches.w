// corpus.md §5.W.16 R-const-name-twice-reaches ❌ W-Name
// A function declared twice whose second declaration reads a `const`: no `const` is evaluated (R-const-name-twice), and R-Comptime clause 2 silences the items whose reach names one without a value, but never the W-Name that is the reason; silencing it too accepts the program, whose run is ill-formed (`LIMIT` has no value).
//~ ERROR W-Name @6
pub const LIMIT: u32 = 3u32;
fn buf_len() -> u32 { 1u32 }
pub fn buf_len() -> u32 { LIMIT }
fn main() -> u32 { buf_len() }
