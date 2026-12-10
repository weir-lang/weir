// corpus.md §5.W.17 R-canon-bound-migrate-callee ❌ R-Canon

// The clause of `DecInt` migrates through `wait`, a helper whose `WorkStealing` clause `migrate()`s, and uses its Δ_inst `t` when `n` is 0. An installation is checked as a `with` of `Decode`'s trait bound, whose clauses take no S edge and whose row capabilities are `any`, so `h.decode` was no migration point: the first installation moved `run`'s task and the second threw through the exclusive `Catch` on the new thread. A canonical clause may not move the task, nor reach a scheduling point, through a callee or a handler it installs (R-Canon clause 3; decision 619). Unchecked, migration.
// --- shared setup ---
effect Decode<Self_> { fallible op decode(n: usize) -> Self_ row {Throw}; }
fn wait() -> Unit { with io = WorkStealing { io.readable() } }
handler DecInt[t: Throw] for Decode<Int> {
    fallible decode(n: usize) {
        if n == 0usize { t.throw("zero") } else { wait() };
        1
    }
}
// --- case ---
//~ ERROR R-Canon @15
canon Decode<Int> = DecInt;
handler Catch(tag: Int) for Throw { raise throw(m: Str) { 0 } }
fn main() -> Int {
    with t = Catch(0) {
        let a = with h = canon Decode<Int>[t] { h.decode(1usize) };
        let b = with h = canon Decode<Int>[t] { h.decode(0usize) };
        a +% b
    }
}
//| trait Decode { fn decode(n: Int) -> Self with Throw; }
//| impl Decode for Int { fn decode(n: Int) -> Int with Throw { if n == 0 { throw("zero") } else { wait() }; 1 } }
