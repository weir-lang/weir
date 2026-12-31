// corpus.md §5.K.42 R-raw-alloc-past-max-slots ❌ W-Type: an unrelated `let`; unchecked, `alloc_raw` of 2^24 + 1 slots, more than the memory limit holds, ends the run (memory limit) once `Passes` has granted them
// Decisions 569 and 17323: `MAX_RAW_SLOTS` is `MAX_MEMORY / SLOT_BYTES` = 2^24 (A-raw-alloc-max-slots has exactly that); a handler answers the request first, which one that refuses it does whatever its size (allocator-that-refuses-a-huge-request).
//~ ERROR W-Type @7
//~ UNCHECKED inconclusive memory
handler Passes[up: Alloc] for Alloc region up { fallible alloc(l: Layout) { event("alloc"); up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[al: Alloc]() -> Int {
    let bad: Bool = 1;
    with a = Passes[al] {
        let p = alloc_raw<Int>[a](16777217usize);
        0
    }
}
