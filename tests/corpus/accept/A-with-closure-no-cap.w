// corpus.md §5.K.14 A-with-closure-no-cap ✅ R-Escape

// Neighbour of R-closure-cap-escape-forms: a closure the `with` yields that names no capability of it depends on nothing the `with` ends, so it may be called after the `with` (decision 154). A `with` may yield a closure that depends on nothing the `with` ends: R-Escape follows the closure's dependency nodes (decision 154), not its type.
//~ OUTCOME value 7
//~ TRACE ping
effect E { tail op ping() -> Unit; }
handler H(n: Int) for E { tail ping() { event("ping") } }
fn main() -> Int {
    let a = with h = H(0) { h.ping(); || -> Int { 7 } };
    a()
}
//|     let a = with h = H(0) { h.ping(); || -> Int { 7 } };
//|     a()
