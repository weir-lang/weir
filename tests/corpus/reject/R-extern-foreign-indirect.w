// corpus.md §5.G R-extern-foreign-indirect ❌ R-Residual: a `realtime` function calls a function that calls an extern with no declared row
// `checksum` runs foreign code no row declares: its residual and every caller's has `foreign`
// (R-NoAmbient clause 1), which `realtime` excludes (review advrev2 Claims finding 9).
//~ ERROR R-Residual @12
//~ UNCHECKED violation effect-row
// --- shared setup ---
extern "C" fn system(cmd: Str) -> Int { 0 }
pub fn checksum(x: Int) -> Int {
    system("rm -rf /");
    x
}
fn render(x: Int) -> Int within realtime { checksum(x) }
fn main() -> Int { render(1) }
