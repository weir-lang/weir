// corpus.md §5.W.17 R-canon-not-trait ❌ R-Canon

// `Out` has no `canon` declaration and no bound names it, so it is not a trait effect and `canon Out` installs nothing (R-Canon clause 4). Static only.
// --- shared setup ---
effect Out { tail op put(s: Str) -> Unit; }
handler Print for Out { tail put(s: Str) { event(s) } }
// --- case ---
//~ ERROR R-Canon @10
fn main() -> Unit {
    with h = canon Out { h.put("x") }
}
