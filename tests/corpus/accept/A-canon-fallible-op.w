// corpus.md §5.W.17 A-canon-fallible-op ✅ R-Canon, R-Conform: a trait op is `fallible` when its row admits an abort, and a canonical clause aborts through its row capability

// `Parse`'s op is `fallible` with row `{ Throw }` (decision 499): R-Conform would forbid the A edge out of a `tail` clause. The installation supplies `t`, the clause throws through it, and `Catch` answers 7. Trace `bad`.
// --- shared setup ---
effect Parse<Self_> { fallible op parse(n: Int) -> Self_ row { Throw }; }
handler ParseBool[t: Throw] for Parse<Bool> {
    fallible parse(n: Int) { if n == 0 { false } else { if n == 1 { true } else { t.throw("bad") } } }
}
canon Parse<Bool> = ParseBool;
handler Catch for Throw { raise throw(m: Str) { event(m); 7 } }
// --- case ---
//~ OUTCOME value 7
//~ TRACE bad
fn main() -> Int {
    with t = Catch {
        let b = with h = canon Parse<Bool>[t] { h.parse(2) };
        if b { 1 } else { 0 }
    }
}
