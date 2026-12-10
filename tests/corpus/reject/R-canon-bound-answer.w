// corpus.md §5.W.17 R-canon-bound-answer ❌ R-Canon

// `abort(v)` answers the installation's `with` with an `Int`, fixing the type of a body the canonical handler never sees: its answer must stay open (R-Canon clause 3, decision 499). Static only.
// --- shared setup ---
effect Parse<Self_> { fallible op parse(n: Int) -> Self_ row { Throw }; }
handler ParseBool[t: Throw] for Parse<Bool> {
    fallible parse(n: Int) { if n == 0 { abort(0) } else { true } }
}
// --- case ---
//~ ERROR R-Canon @11
canon Parse<Bool> = ParseBool;
fn main() -> Int { 0 }
