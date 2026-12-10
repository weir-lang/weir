// corpus.md §5.D.1 A-alloc-two-owner-fields ✅ an allocator handler holding two arenas in its state: its owner fields own no `_`, since it introduces a region of its own, so R-Home clause 15's one owner field does not bind it
// Decision 13017 (the review's L2). Value 1.
//~ OUTCOME value 1
struct P: forget { x: Int }
handler Keeper[up: Alloc](o: Arena, s: Arena) for Alloc region up {
    fallible alloc(l: Layout) { up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
    finally { let o = self.o; destroy o; let s = self.s; destroy s }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = arena[al]();
    with d = Keeper[al](a, b) { let x = new[d] P { x: 1 }; let r = x.x; destroy x; r }
}
