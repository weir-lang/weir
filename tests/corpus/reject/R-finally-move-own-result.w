// corpus.md §5.S.2 R-finally-move-own-result ❌ R-Loan: in `finally[c]`, `p = c.peek()` (a result of the own capability, `&self.k.v`), then `let m = self.k` moves the lent field out, then `*p` (R-Loan clauses 6, 15: a move out of a place ends its loans as a write does; decision 15421)
// Accepted at e1503919f (object-liveness; decision 14979, found by generator): the result's loan lends `self`'s state node (decision 8050), which only a write of a `self` path ended; the move took the field's own node and left the loan live. Rust refuses its twin (E0505).
//~ ERROR R-Loan @9
//~ UNCHECKED violation object-liveness
struct K: forget { v: Int }
effect Of { tail op peek() -> &Int; }
handler OfH(k: K) for Of {
    tail peek() { &self.k.v }
    finally[c] { let p = c.peek(); let m = self.k; let v = *p; () }
}
fn main() -> Int { with c = OfH(K { v: 1 }) { 0 } }
