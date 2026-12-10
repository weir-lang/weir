// corpus.md §5.K.100 R-par-arena-dyn ❌ R-Par: two `par` branches box a `dyn` closure's environment through one arena's `alloc`
// `dyn[a.alloc]` allocates as `new[a.alloc]` does (R-Dyn clause 1), so it writes the arena's allocator state the branches share (decision 774).
//~ ERROR R-Par @10
//~ UNCHECKED violation data-race
effect E { tail op get() -> Int; }
handler C[th: Threads, al: Alloc] for E shared cross {
    tail get() { 0 }
    finally {
        let a = arena[al]();
        with a { par[th] i in 0..2 { let f = dyn[a.alloc] || -> Int { i }; destroy[] f } };
        destroy a
    }
}
fn main[th: Threads, al: Alloc]() -> Int { with c = C[th, al] { c.get() } }
