// corpus.md §5.K.24 R-clause-finally-resume-suspend-level ❌ R-OnAbort
// In `G`'s exclusive `fallible` clause, `H`'s `finally` resumes the body, which suspends on `io` (bound inside the clause) and aborts through Δ_inst `t`: the `finally`'s S edge is the body's, to `io`, not to `t`'s level nor outside the clause, so no R-Loan (an S edge from an outer capability while the clause holds its state) and `G[c]` needs no narrower `t`. The R-OnAbort at the `resume` is `H`'s cleanup crossing. (kills `src/check/eff.rs:816:21: delete match arm (true, Some(o)) in Eff::rename`, `src/check/eff.rs:813:40: replace match guard to_a with true in Eff::rename`)
//~ ERROR R-OnAbort @7
effect E { once op e() -> Unit; }
handler H(mut q: Queue[Unit, once]) for E {
    once e() cont k { push(self.q, k) }
    finally { let k = pop(self.q); resume k(()) on_abort { drop_empty(self.q) }; drop_empty(self.q) }
}
effect P { fallible op p() -> Unit; }
handler G[t: Throw] for P {
    fallible p() { with io = LocalExecutor { with h = H(queue()) { h.e(); io.readable(); t.throw("x") } } }
}
handler Catch for Throw shared { raise throw(m: Str) { () } }
fn main() -> Int {
    with c = Catch { with g = G[c] { g.p() } };
    0
}
