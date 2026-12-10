// corpus.md §5.W.17 A-canon-pattern-disjoint ✅ R-Canon: `canon` declarations at `&Int` and `&Bool` share a head and do not overlap

// The table is keyed by non-overlapping type patterns, not by head constructor (decision 498): `&Int` and `&Bool` have no common instance, so each installation resolves the one whose arguments match. Trace `int, bool`.
// --- shared setup ---
effect Show<Self_> { tail op show(x: Self_) -> Unit; }
handler ShowIntRef for Show<&Int> { tail show(x: &Int) { event("int") } }
handler ShowBoolRef for Show<&Bool> { tail show(x: &Bool) { event("bool") } }
canon Show<&Int> = ShowIntRef;
canon Show<&Bool> = ShowBoolRef;
// --- case ---
//~ OUTCOME value ()
//~ TRACE int, bool
fn main() -> Unit {
    let i = 1;
    let b = true;
    with h = canon Show<&Int> { h.show(&i) };
    with h = canon Show<&Bool> { h.show(&b) }
}
