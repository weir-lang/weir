// corpus.md §5.W.27 R-link-row-undeclared ❌ W-Link: a linked extern declares its row, `with {}` when it is pure: an undeclared one is the top row, foreign code no row declares

// An extern with no row runs foreign code no row declares (R-NoAmbient's `foreign`): a linked C function would have that authority with no capability behind it. A row naming effects is a foreign effect's linked extern, which only a `link` handler calls (`R-foreign-extern-outside`).
//~ ERROR W-Link @5
extern "C" fn c_abs(x: i32) -> i32 link "abs" { x }
fn main() -> Int { from<i32, Int>(c_abs(3i32)) }
