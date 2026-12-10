// corpus.md §5.K.33 R-par-raw-copy-reads ❌ R-Par, R-Linear: `par` outside a handler, branches sharing a non-portable `Ptr`, and `k` never consumed. Unchecked, the branches only copy the slot's `Int` out (reads, no race) and the linear monitor reports `k`
// (kills `src/interp/raw.rs:132:9: replace M<'a, 'p, 't>::raw_moves -> bool with true`, `src/interp/raw.rs:134:30: delete ! in M<'a, 'p, 't>::raw_moves`) A `ptr_read` of a copyable value is a read for the race detector; recording it as a move (a write) makes the two branches race (data-race).
//~ ERROR R-Linear @8
//~ ERROR R-Par @11
//~ UNCHECKED violation linear
struct K: linear {}
fn main[al: Alloc, fr: Free, th: Threads]() -> Int {
    let k = K {};
    let p = alloc_raw<Int>[al](1usize);
    unsafe { ptr_write(p, 4); };
    par[th] i in 0..2 { let v = unsafe { ptr_read(p) }; () };
    unsafe { free_raw[fr](p, 1usize); };
    0
}
