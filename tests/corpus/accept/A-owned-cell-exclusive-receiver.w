// corpus.md §5.S.5 A-owned-cell-exclusive-receiver ✅ value 3: an exclusive handler replaces its `Box` state field between two `peek` results read in turn (decision 7750)
// Neighbour of R-owned-cell-shared-state-replace: an exclusive receiver's state is its own, not shared-reached, so clause 21 does not apply; R-Loan ends the first result at the `swap`, and it is read before.
//~ OUTCOME value 3
//~ TRACE
struct N: forget { k: Int }
effect E { tail op peek() -> &Int; tail op swap(nb: Box[heap] N) -> Box[heap] N; }
handler H[fr: Free[heap]](mut bx: Box[heap] N) for E { tail peek() { &self.bx.k } tail swap(nb: Box[heap] N) { replace(&mut self.bx, nb) } finally { let b = self.bx; destroy[fr] b } }
fn main[al: Alloc, fr: Free]() -> Int { with h = H[fr](new[al] N { k: 1 }) { let s = h.peek(); let a = *s; let old = h.swap(new[al] N { k: 2 }); destroy old; let t = h.peek(); a +% *t } }
