// corpus.md §5.K.52 R-par-raw-move-races-copy ❌ R-Par: `par` outside a handler, branches sharing non-portable `Ptr`s; unchecked, branch 0's `ptr_read` moves the `A` out (a write) and branch 1's `ptr_copy` reads the slot, a data race
// (kills `src/interp/raw.rs:204:9: replace M<'a, 'p, 't>::raw_moves -> bool with false`) Counted as a read, the move races with nothing, and branch 1's copy finds the slot uninitialised (`raw`).
//~ ERROR R-Par @10
//~ UNCHECKED violation data-race
struct A: forget { v: Int }
fn main[al: Alloc, th: Threads]() -> Int {
    let p = alloc_raw<A>[al](1usize);
    let q = alloc_raw<A>[al](1usize);
    unsafe { ptr_write(p, A { v: 4 }); };
    par[th] i in 0..2 {
        if i == 0 { let a = unsafe { ptr_read(p) }; forget a } else { unsafe { ptr_copy(p, q, 1usize) } }
    };
    0
}
