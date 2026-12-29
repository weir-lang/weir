// corpus.md §5.K.208 R-bound-supply-of-two-capabilities-in-a-limit ❌ R-BoundSupply: a block within `soft` builds a handler from `pr` and `al`, whose rows `soft` leaves out, and its value is a borrow of an arena declared outside it, which may leave the block
// Found by breaking the self-hosted check: with a mutant of `is_feature` (known.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-BoundSupply @9
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) {} }
effect K { linear op a() -> Unit; }
handler Done[pr: Process, al: Alloc] for K { linear a() cont k { let r = resume k(()); pr.abort() } }
limit soft = names only {Alloc, Free, Process, K} ground {} ; fn main[pr: Process, al: Alloc]() -> Unit { with bk = Bk[al] { let a = arena[bk](); let x = within soft { with h = Done[pr, al] { h.a(); let z_w = &mut a ; z_w } };} }
