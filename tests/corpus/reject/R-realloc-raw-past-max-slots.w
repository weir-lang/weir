// corpus.md §5.K.153 R-realloc-raw-past-max-slots ❌ W-Type: an unrelated `let`; unchecked, `realloc_raw` to 2^24 + 1 slots, more than the memory limit holds, ends the run (memory limit) before `Refuse` runs
// (kills `src/interp/raw.rs:359:22: replace > with == in M<'a, 'p, 't>::raw_op`) R-raw-alloc-past-max-slots's `realloc_raw` twin (decision 1420; A-realloc-raw-max-slots has exactly 2^24): under the mutant the handler's `resize` is performed and `Refuse` halts.
//~ ERROR W-Type @7
//~ UNCHECKED inconclusive memory
handler Refuse[up: Alloc, f: Fatal] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { event("resize"); f.fatal("refused") } }
fn main[al: Alloc, f: Fatal]() -> Int {
    let bad: Bool = 1;
    with a = Refuse[al, f] {
        let p = alloc_raw<u8>[a](1usize);
        let q = unsafe { realloc_raw[a](p, 1usize, 16777217usize) };
        unsafe { free_raw[a](q, 16777217usize) };
        0
    }
}
