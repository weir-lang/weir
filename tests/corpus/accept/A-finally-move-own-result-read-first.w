// corpus.md §5.S.2 A-finally-move-own-result-read-first ✅ R-Loan: in `finally[c]`, `p = c.peek()` read before `let m = self.k` moves the lent field out: a loan ended after its last use ends nothing anyone sees (R-Loan clauses 6, 15; decision 15421)
// Rust accepts its twin. The neighbour of R-finally-move-own-result.
struct K: forget { v: Int }
effect Of { tail op peek() -> &Int; }
handler OfH(k: K) for Of {
    tail peek() { &self.k.v }
    finally[c] { let p = c.peek(); let v = *p; let m = self.k; () }
}
fn main() -> Int { with c = OfH(K { v: 1 }) { 0 } }
