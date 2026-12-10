// corpus.md §5.W.17 A-canon-bound-callee-quiet ✅ R-Canon: a canonical clause may call helpers that neither move the task nor reach a scheduling point, and pass them its row capability

// As R-canon-bound-migrate-callee, where the clause calls `check[t](n)`, which throws through the row capability (what the trait bound's clause does too), and `tally()`, which installs a handler whose clause does not suspend. The exclusive `Catch` stays on `main`'s thread (R-Canon clause 3, decision 619). Trace `zero`; value 1.
// --- shared setup ---
effect Decode<Self_> { fallible op decode(n: usize) -> Self_ row {Throw}; }
effect Ctr { tail op next() -> Int; }
handler Count(mut n: Int) for Ctr { tail next() { self.n = self.n +% 1; self.n } }
fn tally() -> Int { with c = Count(0) { c.next() } }
fn check[t: Throw](n: usize) -> Unit { if n == 0usize { t.throw("zero") } else { () } }
handler DecInt[t: Throw] for Decode<Int> { fallible decode(n: usize) { check[t](n); tally() } }
canon Decode<Int> = DecInt;
// --- case ---
//~ OUTCOME value 1
//~ TRACE zero
handler Catch for Throw { raise throw(m: Str) { event(m); 1 } }
fn main() -> Int {
    with t = Catch {
        let a = with h = canon Decode<Int>[t] { h.decode(1usize) };
        let b = with h = canon Decode<Int>[t] { h.decode(0usize) };
        a +% b
    }
}
//| trait Decode { fn decode(n: Int) -> Self with Throw; }
//| impl Decode for Int { fn decode(n: Int) -> Int with Throw { check(n); tally() } }
