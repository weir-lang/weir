// corpus.md §5.K.153 A-realloc-raw-arena-addresses ✅ R-UnsafeScope: an arena's `realloc_raw` grows its newest block in place, at the address it was at, and moves an older one to a new address (value 1, trace `in place, moved`)
// (kills `src/interp/raw.rs:368:21: delete match arm InstKind::Region(r) in M<'a, 'p, 't>::raw_op`, `src/interp/raw.rs:384:46: replace != with == in M<'a, 'p, 't>::raw_op`, `src/interp/raw.rs:385:25: replace && with || in M<'a, 'p, 't>::raw_op`) Decision 1420: an arena tries `owner_resize` (natively `weir_rt_arena_resize`), which grows only its newest block; addresses are compared modulo 4096 by `ptr_align_offset`, within the arena's chunk. Without the owner arm the arena is run as a handler, whose `resize` leaves the block, so both move (`moved, moved`), as under the second mutant, where the arena never tries; under the third it takes any block as grown without trying, `q` too (`in place, in place`).
//~ OUTCOME value 1
//~ TRACE in place, moved
fn main[al: Alloc]() -> Int {
    let s = arena[al]();
    let x = with s {
        let p = alloc_raw<u8>[s.alloc](1usize);
        unsafe { ptr_write(p, 7u8) };
        let at = unsafe { ptr_align_offset(p, 4096usize) };
        let q = unsafe { realloc_raw[s.alloc](p, 1usize, 2usize) };
        if unsafe { ptr_align_offset(q, 4096usize) } == at { event("in place") } else { event("moved") };
        let later = alloc_raw<u8>[s.alloc](1usize);
        let r = unsafe { realloc_raw[s.alloc](q, 2usize, 3usize) };
        if unsafe { ptr_align_offset(r, 4096usize) } == at { event("in place") } else { event("moved") };
        if unsafe { ptr_read(r) } == 7u8 { 1 } else { 0 }
    };
    destroy s;
    x
}
