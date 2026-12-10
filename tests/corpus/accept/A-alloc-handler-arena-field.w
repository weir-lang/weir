// corpus.md §5.K.55 A-alloc-handler-arena-field ✅ R-Escape: an arena moved into an allocator's owner field takes its region along: the allocator does not depend on the moved binder (value 1)
// As A-handler-generic-owner-field for an allocator, whose owner field owns no region of the instance (R-Home clause 15): `Keeper[al](a)`'s instance depends on `al` alone, not on `a`, which the move ended. Decision 685 reported R-Escape at the `with` and at `new[d]`.
//~ OUTCOME value 1
struct P: forget { x: Int }
handler Keeper[up: Alloc](o: Arena) for Alloc region up {
    fallible alloc(l: Layout) { up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
    finally { let o = self.o; destroy o }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with d = Keeper[al](a) { let b = new[d] P { x: 1 }; let r = b.x; destroy b; r }
}
