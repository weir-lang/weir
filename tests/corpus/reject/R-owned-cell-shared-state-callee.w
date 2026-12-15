// corpus.md §5.S.5 R-owned-cell-shared-state-callee ❌ W-Type, R-SharedState, R-HandOut: R-owned-cell-shared-state-replace with the `replace` in a callee handed `&mut self.bx` (OwnedCell hunt h28, decision 7752)
// Clause 21 judges every `&mut p` of a shared-reached owner, a call's argument as much as a built-in's operand: the callee takes the `&mut` for unique and frees the box `s` points into. Unchecked, object-liveness reports `*s`.
//~ ERROR R-HandOut @10
//~ ERROR R-SharedState @10
//~ ERROR W-Type @10
//~ UNCHECKED violation object-liveness
struct N: forget { k: Int }
fn swap_in(b: &mut Box[heap] N, nb: Box[heap] N) -> Box[heap] N { replace(b, nb) }
effect E { tail op peek() -> &Int; tail op swap(nb: Box[heap] N) -> Box[heap] N; }
handler H[fr: Free[heap]](mut bx: Box[heap] N) for E shared { tail peek() { &self.bx.k } tail swap(nb: Box[heap] N) { swap_in(&mut self.bx, nb) } finally { let b = self.bx; destroy[fr] b } }
fn main[al: Alloc, fr: Free]() -> Int { with h = H[fr](new[al] N { k: 1 }) { let s = h.peek(); let old = h.swap(new[al] N { k: 2 }); destroy old; *s } }
