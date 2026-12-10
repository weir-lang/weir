// corpus.md §5.K.42 R-raw-alloc-past-max-slots ❌ W-Type: an unrelated `let`; unchecked, `alloc_raw` of 2^24 + 1 slots, more than the memory limit holds, ends the run (memory limit) before `Refuse` runs
// (kills `src/interp/raw.rs:32:52: replace / with *`) Decision 569: `MAX_RAW_SLOTS` is `MAX_MEMORY / SLOT_BYTES` = 2^24 (A-raw-alloc-max-slots has exactly that); under the mutant the request is performed and `Refuse` halts.
//~ ERROR W-Type @7
//~ UNCHECKED inconclusive memory
handler Refuse[up: Alloc, f: Fatal] for Alloc region up { fallible alloc(l: Layout) { event("alloc"); f.fatal("refused") } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[al: Alloc, f: Fatal]() -> Int {
    let bad: Bool = 1;
    with a = Refuse[al, f] {
        let p = alloc_raw<Int>[a](16777217usize);
        0
    }
}
