// corpus.md §5.K.153 R-realloc-raw-past-max-slots ❌ W-Type: an unrelated `let`; unchecked, `realloc_raw` to 2^24 + 1 slots, more than the memory limit holds, ends the run (memory limit) once `Passes` has granted them
// R-raw-alloc-past-max-slots's `realloc_raw` twin (decisions 1420 and 17323; A-realloc-raw-max-slots has exactly 2^24).
//~ ERROR W-Type @7
//~ UNCHECKED inconclusive memory
handler Passes[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { event("resize"); up.resize(p, l) } }
fn main[al: Alloc]() -> Int {
    let bad: Bool = 1;
    with a = Passes[al] {
        let p = alloc_raw<u8>[a](1usize);
        let q = unsafe { realloc_raw[a](p, 1usize, 16777217usize) };
        unsafe { free_raw[a](q, 16777217usize) };
        0
    }
}
