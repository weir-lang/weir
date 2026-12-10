// corpus.md §5.S.2 A-state-lend-own-finally-read-before-write ✅ value 1: R-state-lend-own-finally-write with `*p` read before `self.x = 5`, and the result in a struct dead before it too
// The result's loan of `self`'s state (decision 8050) ends at the write, but nothing holding it is used after: a write ends loans, it reports only a later use (R-Loan clause 22).
//~ OUTCOME value 1
struct K: forget { r: &Int }
effect Rd { tail op peek() -> &Int; }
handler S(mut x: Int, mut seen: Int) for Rd {
    tail peek() { &self.x }
    finally[c] { let p = c.peek(); let a = *p; let k = K { r: c.peek() }; self.seen = a +% *k.r; self.x = 5; () }
}
fn main() -> Int { with h = S(1, 0) { let p = h.peek(); *p } }
