// corpus.md §5.K.208 R-spawn-closure-box-that-reads-what-its-argument-frees ❌ R-Spawn: a boxed closure reads a node, and is called with the option that owns an arena whose `free` writes that node
// Found by breaking the self-hosted check: with a mutant of `taken` (beside.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Spawn @12
//~ UNCHECKED outcome
struct K: forget copy { v: Int }
handler Wr<r: region>[up: Alloc](y: Ref[r] K) for Alloc region up shared {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { let y = self.y; y.v = 99; up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) {}
}
fn mk[b: Alloc]() -> Option<Arena> { let a = arena[b](); Some<Arena>(a) }
fn main[al: Alloc]() -> Int { let a = arena[al](); let y = alloc_ref(a, K { v: 3 }); with b = Wr[al](y) { let o = mk[b](); let m = &*y; let d = dyn[al] & |h: &mut Option<Arena>| -> Int { if m.v < 10 { 0} else { 0} }; let n = d(&mut o); destroy d; 0} }
