// corpus.md §5.S.2 A-state-lend-own-finally-outer-instance ✅ value 1: a clause of `T[r]` takes `r.peek()` of the outer instance `S` and writes its own `self.y` before reading it
// Decision 8012's p3. The result borrows the outer instance's state, not `self`'s: the clause's write of its own field ends no loan of it (decision 8050 gives a result a loan of `self`'s state only where it reaches that state's node).
//~ OUTCOME value 1
effect Rd { tail op peek() -> &Int; }
effect Go { tail op go() -> Int; }
handler S(x: Int, mut b: Int) for Rd { tail peek() { &self.x } }
handler T[r: Rd](mut y: Int) for Go { tail go() { let p = r.peek(); self.y = 5; *p } }
fn main() -> Int { with h = S(1, 0) { with t = T[h](0) { t.go() } } }
