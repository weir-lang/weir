// corpus.md §5.W.17 R-reflect-lit-linear-abort ❌ R-Canon

// As A-reflect-lit-linear-tail with `make` `fallible`: an abort at the second field strands the first, linear and pending (R-Edge clause 2), so `DeriveMake`'s clause checks only if `t.throw` cannot abort. The failure is a capability-derived fact, so it is blamed on the capability (R-Bound clause 9): R-Canon at the declaration, the canonical handler needing `t.throw: terminal` where `Make`'s trait bound supplies a `raise` `Throw` (clause 3). A hand-written `MakeL` building `L { m: …, k: … }` as a plain literal reports the same pair (decision 823). Unchecked, the run abandons the evaluated `M`.
// --- shared setup ---
effect Make<Self_: linear> { fallible op make() -> Self_ row { Throw }; }
struct M: linear { n: Int }
handler MakeM[t: Throw] for Make<M> {
    fallible make() { if coin() { t.throw("no") } else { M { n: 0 } } }
}
canon Make<M> = MakeM;
handler DeriveMake<T: linear reflect struct(Make)>[t: Throw] for Make<T> {
    fallible make() { T { [f]: with h = canon Make<f>[t] { h.make() } } }
}
struct L: linear { m: M, k: M }
handler Catch for Throw { raise throw(m: Str) { 0 } }
// --- case ---
//~ ERROR R-Canon @19
//~ UNCHECKED violation linear
canon Make<L> = DeriveMake<L>;
fn main() -> Int {
    with t = Catch {
        let l = with h = canon Make<L>[t] { h.make() };
        discard l;
        0
    }
}
