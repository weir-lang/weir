// corpus.md §5.K.14 A-alloc-region-from-arena ✅ A user allocator with `region up` serves the arena and introduces no region of its own, so destroying its box needs no `free⟨a⟩` (`value 1`, trace `alloc`)

// (kills `src/check/handlers.rs:240:64: replace && with || in Checker<'p>::check_with`) A user allocator with `region up` serves `up`'s arena and introduces no region of its own, so a box it allocates is freed with the arena and `destroy` needs no `free⟨a⟩`.
//~ OUTCOME value 1
//~ TRACE alloc
struct P: forget { x: Int }
handler MyAlloc[up: Alloc] for Alloc region up { fallible alloc(l: Layout) { event("alloc"); up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a { with m = MyAlloc[a.alloc] { let b = new[m] P { x: 1 }; destroy b; 1 } }
}
//| struct P: forget { x: Int }
//| handler MyAlloc[up: Alloc] for Alloc in up { fallible alloc(l: Layout) { event("alloc"); up.alloc(l) } fn free(p: Mem) { up.free(p) } fn resize(p: &mut Mem, l: Layout) { up.resize(p, l) } }
//| fn main() -> Int {
//|     let a = arena();
//|     with a { with m = MyAlloc[a.alloc] { let b = new[m] P { x: 1 }; destroy b; 1 } }
//| }
