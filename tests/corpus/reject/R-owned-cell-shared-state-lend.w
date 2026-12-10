// corpus.md §5.S.5 R-owned-cell-shared-state-lend ❌ W-Type, R-SharedState: a `shared` clause lends `&mut self.bx` of its `Box` state to a callee, which nothing then observes (decision 7750; Kernel W fragment)
// The fragment form of R-owned-cell-shared-state-callee (OwnedModel probe): clause 21 refuses every `&mut` of a shared-reached owner whatever the callee does, so the rule is stated where `KW.check` transcribes it. No monitor fires: `touch` only reads. Since R-SharedState clause 8 (decisions 8061, 8064) the borrow of the `mut` field `self.bx` is R-SharedState too, as its `Int` neighbour's now is (R-owned-cell-shared-state-lend-int, formerly an accept case); W-Type clause 21 still decides it.
//~ ERROR R-SharedState @8
//~ ERROR W-Type @8
struct N: forget { k: Int }
fn touch(b: &mut Box[heap] N) -> Int { b.k }
effect E { tail op poke() -> Int; }
handler H[fr: Free[heap]](mut bx: Box[heap] N) for E shared { tail poke() { touch(&mut self.bx) } finally { let b = self.bx; destroy[fr] b } }
fn main[al: Alloc, fr: Free]() -> Int { with h = H[fr](new[al] N { k: 1 }) { h.poke() } }
