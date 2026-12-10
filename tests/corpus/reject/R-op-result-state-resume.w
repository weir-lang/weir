// corpus.md §5.P.2 R-op-result-state-resume ❌ R-Escape, R-Escape

// `once get() cont k { resume k(&self.g) }`, with `finally` destroying `self.g`, and `let r = with e = H(…) { e.get() }; r.v`: the `with`'s value borrows the state (R-Escape at the `with` and at `r.v`). The answer type is abstract in the body instance; the clause's value, the `with`'s, borrowing the state is the R-Escape at the `with` (before decision 334 the recheck at the `with` also reported it in the clause, with a note there). Unchecked, object-liveness monitor.
//~ ERROR R-Escape @11
//~ ERROR R-Escape @12
//~ UNCHECKED violation object-liveness
struct G: destruct { v: Int } drop { event("drop") }
effect E { once op get() -> &G; }
handler H(g: G) for E { once get() cont k { resume k(&self.g) } finally { let g = self.g; destroy g } }
fn main() -> Int {
    let r = with e = H(G { v: 5 }) { e.get() };
    r.v
}
