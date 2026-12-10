// corpus.md §5.G A-extern-declared-row-realtime ✅ an extern with a declared empty row is called from `realtime` code one call deep
// A declared row is a trust assertion: it stops `foreign` (R-NoAmbient clause 1). Outside a
// package no permission is needed (R-UnsafePackage).
// --- shared setup ---
extern "C" fn mix(a: Int, b: Int) -> Int with {} { a +% b }
pub fn checksum(x: Int) -> Int { mix(x, 1) }
fn render(x: Int) -> Int within realtime { checksum(x) }
fn main() -> Int { render(1) }
