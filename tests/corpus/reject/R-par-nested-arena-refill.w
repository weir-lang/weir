// corpus.md §5.K.100 R-par-nested-arena-refill ❌ R-Par: each `par` branch makes its own arena over a shared arena's `alloc`; their first allocations refill from the shared one
// The inner arenas are the branches' own, but each takes its chunks through `a.alloc`, so naming it as a backing is a use of `a`'s allocator (R-Owner clause 5, decision 774).
//~ ERROR R-Par @10
//~ UNCHECKED violation data-race
effect E { tail op run() -> Int; }
handler C[th: Threads, al: Alloc] for E shared cross {
    tail run() {
        let a = arena[al]();
        with a {
            par[th] i in 0..2 { let s = arena[a.alloc](); let r = alloc_ref(s, i); destroy s }
        };
        destroy a;
        1
    }
}
fn main[th: Threads, al: Alloc]() -> Int { with c = C[th, al] { c.run() } }
