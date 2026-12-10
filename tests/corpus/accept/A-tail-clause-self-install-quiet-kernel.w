// corpus.md §5.K.68 A-tail-clause-self-install-quiet-kernel ✅ R-Bound: `go`'s `tail` clause installs `H` around a body that performs nothing, so `stop`'s throw through `d` never leaves it and `go` does not abort
// Decision 747 (run-order S6): the escapes of `stop`'s `fallible` clause are taken where `stop` runs, not at each `with` of `H`. Before it the model took them at the inner `with`, gave the `tail` clause an A edge through `d`, and reported R-Bound at `main`'s `with` (the shape of generator seed 5713).
//~ OUTCOME value 7
effect E { tail op go() -> Int; fallible op stop() -> Int; }
handler H[d: Throw] for E {
    tail go() { with w = H[d] { 7 } }
    fallible stop() { d.throw("s") }
}
fn main[t: Throw]() -> Int { with h = H[t] { h.go() } }
