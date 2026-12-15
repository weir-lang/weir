// corpus.md §5.S.5 R-owned-cell-shared-state-replace ❌ W-Type, R-SharedState, R-HandOut: a `shared` handler's `swap` clause replaces its `Box` state field while the `peek` clause's result borrows into it (OwnedCell hunt h01, decision 7752)
// A `shared` receiver's state is shared-reached (W-Type clause 15): every clause entered beside the one that lent `s` writes it, so its owners are immutable there as a handle's are. Unchecked, object-liveness reports `*s`. Neighbour: A-owned-cell-exclusive-receiver (R-Loan sees the exclusive receiver's loan).
//~ ERROR R-HandOut @9
//~ ERROR R-SharedState @9
//~ ERROR W-Type @9
//~ UNCHECKED violation object-liveness
struct N: forget { k: Int }
effect E { tail op peek() -> &Int; tail op swap(nb: Box[heap] N) -> Box[heap] N; }
handler H[fr: Free[heap]](mut bx: Box[heap] N) for E shared { tail peek() { &self.bx.k } tail swap(nb: Box[heap] N) { replace(&mut self.bx, nb) } finally { let b = self.bx; destroy[fr] b } }
fn main[al: Alloc, fr: Free]() -> Int { with h = H[fr](new[al] N { k: 1 }) { let s = h.peek(); let old = h.swap(new[al] N { k: 2 }); destroy old; *s } }
