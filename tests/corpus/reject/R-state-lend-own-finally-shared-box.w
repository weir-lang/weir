// corpus.md §5.S.2 R-state-lend-own-finally-shared-box ❌ R-HandOut, R-Loan, R-SharedState: a `shared` receiver's `finally[c]` takes `p = c.peek()` (`&*self.x` over `x: Box[heap] Int`), replaces and destroys the box, then reads `*p`
// Found by the hunt of decision 8050. A `shared` receiver's result lends `self`'s state shared (R-Loan clause 4), but a write ends a shared loan as an exclusive one (clause 15): the `replace` of `self.x` ends it, and `*p` reads the destroyed box. Object-liveness sees the read.
//~ ERROR R-HandOut @9
//~ ERROR R-SharedState @9
//~ ERROR R-Loan @10
//~ UNCHECKED violation object-liveness
effect Rd { tail op peek() -> &Int; }
handler S[al: Alloc[heap]](mut x: Box[heap] Int) for Rd shared {
    tail peek() { &*self.x }
    finally[c] { let p = c.peek(); let o = replace(&mut self.x, new[al] (7)); destroy[al] o; let v = *p; let z = self.x; destroy[al] z; () }
}
fn main[al: Alloc]() -> Unit { with h = S[al](new[al] (1)) { () } }
