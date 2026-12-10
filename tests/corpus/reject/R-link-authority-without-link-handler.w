// corpus.md §5.K.203 R-link-authority-without-link-handler ❌ W-Link clause 2: a linked extern with authority is called only in a `link` handler, also in a program that declares none
// `c_abs` declares a row (`block`) and a `link` name, so it has authority; `main` calls it directly, and no `link` handler exists to reach it through: W-Link at the call (`check_foreign` checks calls whenever authority or a linked handler exists).
//~ ERROR W-Link @5
extern "C" fn c_abs(x: i32) -> i32 with { block } link "abs";
fn main() -> Int { let y = c_abs(0i32 -% 3i32); if y == 3i32 { 1 } else { 0 } }
