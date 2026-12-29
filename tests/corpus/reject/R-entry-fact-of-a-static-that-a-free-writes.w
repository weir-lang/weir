// corpus.md §5.K.208 R-entry-fact-of-a-static-that-a-free-writes ❌ R-EntryFact: emptying `o` frees an arena of `b`, whose `free` writes the static the fact is about, through a pointer
// Found by breaking the self-hosted check: with a mutant of `reads` (aim.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-EntryFact @11
//~ UNCHECKED violation fact
struct K: forget copy { v: Int }
handler Wr<r: region>[up: Alloc](y: Ref[r] K) for Alloc region up shared { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { let y = self.y; let s = unsafe { ptr_mut(last()) }; (*s).v = 99; up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
fn need(x: Int) -> Int requires x < 10 { x }
fn mk[b: Alloc]() -> Option<Arena> { let a = arena[b](); let r = alloc_ref(a, 1); Some<Arena>(a) }
fn empty(h: &mut Option<Arena>) -> Unit { *h = None<Arena>() }
static last: K;
fn main[al: Alloc]() -> Int { let a = arena[al](); let y = alloc_ref(a, K { v: 3 }); with b = Wr[al](y) { let o = mk[b](); let m = unsafe { ptr_ref(last()) }; if (*m).v < 10 { empty(&mut o); need((*m).v) } else { 0 }  } }
