// corpus.md §5.K.33 A-raw-alloc-max-slots ✅ `alloc_raw` of exactly `MAX_RAW_SLOTS` (2^24) slots is within the limit: it performs `alloc`, which this handler refuses
// (kills `src/interp/raw.rs:176:24: replace > with >= in M<'a, 'p, 't>::raw_op`) Only a count above 2^24 ends the run (memory limit); at 2^24 the `alloc` is performed and `Refuse` halts before any slot exists. Outcome halt `refused`, trace `alloc, fatal:refused`.
//~ OUTCOME halt "refused"
//~ TRACE alloc, fatal:refused
handler Refuse[up: Alloc, f: Fatal] for Alloc region up { fallible alloc(l: Layout) { event("alloc"); f.fatal("refused") } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[al: Alloc, f: Fatal]() -> Int {
    with a = Refuse[al, f] {
        let p = alloc_raw<Int>[a](16777216usize);
        0
    }
}
