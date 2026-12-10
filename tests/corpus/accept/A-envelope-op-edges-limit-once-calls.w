// corpus.md §5.J A-envelope-op-edges-limit-once-calls ✅ R-Envelope: a `once` clause calls its callback before its `resume`, the op declaring it `within edges {}`; the perform site's closure takes no edge (decision 13746)
// The perform site is held to the declared limit (R-Envelope clauses 1, 12), so the clause admits only those edges for it (clause 11): the callback cannot abort past `k`. Without the limit the clause is R-Envelope, as the perform site's closure may take {A, S}.
//~ OUTCOME value 4
// --- shared setup ---
effect E { once op go(f: fn() -> Int within edges {}) -> Int; }
handler H for E shared { once go(f: fn() -> Int) cont k { let v = f(); resume k(v +% 1) } }
fn main() -> Int {
    let y = 3;
    with h = H { h.go(|| -> Int { y }) }
}
