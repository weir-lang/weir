// corpus.md §5.K.153 A-realloc-raw-max-slots ✅ R-UnsafeScope: `realloc_raw` to exactly `MAX_RAW_SLOTS` (2^24) slots is within the limit: it performs `resize`, which this handler refuses
// (kills `src/interp/raw.rs:359:22: replace > with >= in M<'a, 'p, 't>::raw_op`) A-raw-alloc-max-slots's `realloc_raw` twin (decision 1420): only a count above 2^24 ends the run (memory limit); at 2^24 the handler's `resize` runs and `Refuse` halts before any slot moves. Outcome halt `refused`, trace `resize, fatal:refused`.
//~ OUTCOME halt "refused"
//~ TRACE resize, fatal:refused
handler Refuse[up: Alloc, f: Fatal] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { event("resize"); f.fatal("refused") } }
fn main[al: Alloc, f: Fatal]() -> Int {
    with a = Refuse[al, f] {
        let p = alloc_raw<u8>[a](1usize);
        let q = unsafe { realloc_raw[a](p, 1usize, 16777216usize) };
        unsafe { free_raw[a](q, 16777216usize) };
        0
    }
}
