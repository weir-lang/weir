// corpus.md §5.W.17 R-canon-fallible-no-abort ❌ R-Canon

// `Show`'s op is `fallible`, but its row `{ Stderr }` has no op with an A edge: a trait op is `fallible` only when its row admits an abort (R-Canon clause 2, decision 499). Static only.
// --- shared setup ---
effect Show<Self_> { fallible op show(x: &Self_) -> Unit row { Stderr }; }
handler ShowInt[s: Stderr] for Show<Int> { fallible show(x: &Int) { s.write("int") } }
// --- case ---
//~ ERROR R-Canon @5
canon Show<Int> = ShowInt;
fn main() -> Int { 0 }
