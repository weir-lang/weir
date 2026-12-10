// corpus.md §5.K.100 R-par-arena-alloc-raw ❌ R-Par: R-par-finally-arena-new in a clause, with `alloc_raw` through the arena's `alloc`
// `alloc_raw[a.alloc]` takes the arena's allocator state as `new` does: the use of an owner's `alloc` capability writes it (`recheck_caps`, decision 774).
//~ ERROR R-Par @10
//~ UNCHECKED violation data-race
effect E { tail op run() -> Int; }
handler C[th: Threads, al: Alloc] for E shared cross {
    tail run() {
        let a = arena[al]();
        with a {
            par[th] i in 0..2 { let p = alloc_raw<Int>[a.alloc](1usize); () }
        };
        destroy a;
        1
    }
}
fn main[th: Threads, al: Alloc]() -> Int { with c = C[th, al] { c.run() } }
