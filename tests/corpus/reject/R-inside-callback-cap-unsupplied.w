// corpus.md §5.K.182 R-inside-callback-cap-unsupplied ❌ W-Arity: a callback call supplies fewer capabilities than its type takes, and the first one's bound names the missing one
// The `inside(b)` check looked up the capability supplied for `b` by position and panicked when the call supplied none (found by mutation, `WEIR_MUT_SEED=20262182` mutants 2448690 and 2786652, a checker panic at 43d10ce8). An unsupplied capability has its own diagnostic, so the bound check skips it.

// --- shared setup ---
effect E { tail op e() -> Unit; }
handler H for E { tail e() { () } }
// --- case ---
//~ ERROR W-Arity @10
fn run(body: fn[a: E inside(b), b: E]() -> Unit) -> Unit {
    with x = H { body[x]() }
}
fn main() -> Unit { () }
