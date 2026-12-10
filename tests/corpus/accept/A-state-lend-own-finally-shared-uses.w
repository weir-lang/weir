// corpus.md §5.S.2 A-state-lend-own-finally-shared-uses ✅ value 0: a `shared` receiver's `finally[c]` keeps `c.peek()` across a second `c.peek()` and reads both, writing `self.x` only after
// The results lend `self`'s state shared (decision 8050, in the receiver's mode, R-Loan clause 4): a `shared` use meets a shared borrow, and the write after the last read ends loans nothing uses. `peek` lends `self.k`, a field `S` does not declare `mut`; the result lends `self` at no known path (decision 8050), so writing `self.x` still ends both loans. It lent `self.x` itself, a `mut` field and a cell no `shared` clause borrows since R-SharedState clause 8 (decisions 8061, 8062); `finally` is no clause there.
//~ OUTCOME value 0
effect Rd { tail op peek() -> &Int; }
handler S(k: Int, mut x: Int, mut seen: Int) for Rd shared {
    tail peek() { &self.k }
    finally[c] { let p = c.peek(); let q = c.peek(); self.seen = *p +% *q; self.x = 5; () }
}
fn main() -> Int { with h = S(1, 1, 0) { 0 } }
