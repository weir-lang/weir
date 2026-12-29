// corpus.md §5.K.208 A-spawn-destructor-of-an-arena-beside-another-node ✅ R-Spawn: a struct with a `drop` owns an arena whose `free` writes one node and borrows another, of another arena (value 0)
// Found by breaking the self-hosted check: with a mutant of `drops` (together.weir) it told otherwise, and no case of a bounded pass showed it.
//~ OUTCOME value 0
struct K: forget copy { v: Int }
handler Uw<r: region>[up: Alloc](y: Ref[r] K) for Alloc region up shared { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { let y = self.y; y.v = 99; up.free(m) } tail resize(m: &mut Mem[_], l: Layout) {} }
fn mk[b: Alloc]() -> Arena { let a = arena[b](); a }
struct H: destruct { o: Option<Arena>, y: &K } drop {}
fn main[al: Alloc]() -> Int { let a0 = arena[al](); let a7 = arena[al](); let y = alloc_ref(a0, K { v: 3 }); let k = alloc_ref(a7, K { v: 3 }); with b = Uw[al](y) { let g = H { o: Some<Arena>(mk[b]()), y: &*k }; destroy g }; 0}
