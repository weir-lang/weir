// corpus.md §5.K.207 R-bound-supplied-op-answers-an-arena-held-across ❌ R-Bound: `up` holds the arena that `g.give()` answers across a suspension under a `strict` migrating executor, so `g` owes `shared`; `H` allocates it through an exclusive `T`
// What an op answers brings the allocator of whoever is supplied for it.
//~ ERROR R-Bound @9
//~ UNCHECKED outcome
handler T[u: Alloc] for Alloc region u { tail alloc(l: Layout) { u.alloc(l) } tail free(m: Mem[_]) { u.free(m) } tail resize(m: &mut Mem[_], l: Layout) { u.resize(m, l) } }
effect G { tail op give() -> Arena; }
handler H[c: Alloc] for G { tail give() { arena[c]() } }
fn up[g: G]() -> Int { let a = g.give(); with io = WorkStealing { io.readable() }; destroy a; 0 }
fn main[al: Alloc]() -> Int { with t = T[al] { with g = H[t] { up[g]() } } }
