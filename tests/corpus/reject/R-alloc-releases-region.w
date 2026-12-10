// corpus.md §5.L.2 R-alloc-releases-region ❌ W-Move, R-Escape, R-Owner

// The allocator's clause releases the arena it allocates from, so the allocation lands in a released region (region-liveness monitor). The constructor argument also moves `a` after `a.alloc` was resolved for the same `with` (R-Owner, decision 68).
//~ ERROR W-Move @10
//~ ERROR R-Escape @14
//~ ERROR R-Owner @14
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
handler Doomed[up: Alloc](o: Arena) for Alloc region up {
    fallible alloc(l: Layout) { let o = self.o; destroy o; up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a { with d = Doomed[a.alloc](a) { let b = new[d] P { x: 1 }; forget b; 1 } }
}
//| handler Doomed[up: Alloc](o: Arena) for Alloc in up { fallible alloc(l: Layout) { let o = self.o; destroy o } }
//| with a { with d = Doomed[a.alloc](a) { let b = new[d] P { x: 1 }; forget b; 1 } }
