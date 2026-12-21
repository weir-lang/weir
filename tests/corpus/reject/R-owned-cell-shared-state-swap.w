// corpus.md §5.S.5 R-owned-cell-shared-state-swap ❌ W-Type, R-SharedState, R-HandOut: R-owned-cell-shared-state-replace with `swap`: a `shared` handler's clause swaps its `Box` state field out while the `peek` clause's result borrows into it
// A `shared` receiver's state is shared-reached (W-Type clause 15), so an owner in it is not swapped (clause 21), as it is not replaced, and a `mut` field is no `&mut` operand's place but a built-in's that lends nothing (R-SharedState clause 8). Unchecked, object-liveness reports `*s`.
//~ ERROR R-HandOut @9
//~ ERROR R-SharedState @9
//~ ERROR W-Type @9
//~ UNCHECKED violation object-liveness
struct N: forget { k: Int }
effect E { tail op peek() -> &Int; tail op put(nb: Box[heap] N) -> Box[heap] N; }
handler H[fr: Free[heap]](mut bx: Box[heap] N) for E shared { tail peek() { &self.bx.k } tail put(nb: Box[heap] N) { let b = nb; swap(&mut self.bx, &mut b); b } finally { let b = self.bx; destroy[fr] b } }
fn main[al: Alloc, fr: Free]() -> Int { with h = H[fr](new[al] N { k: 1 }) { let s = h.peek(); let old = h.put(new[al] N { k: 2 }); destroy old; *s } }
