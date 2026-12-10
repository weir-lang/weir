// corpus.md §5.K.100 A-par-arena-per-branch ✅ R-Par: R-par-finally-arena-new with each branch boxing through an arena of its own over the handler's `al`
// Each branch's arena, and so its allocator state, is the branch's: `new`, `alloc_raw` and `dyn` through it write nothing the branches share (value 0).
//~ OUTCOME value 0
effect E { tail op get() -> Int; }
struct B: forget { v: Int }
handler C[th: Threads, al: Alloc] for E shared cross {
    tail get() { 0 }
    finally {
        par[th] i in 0..2 {
            let a = arena[al]();
            with a {
                let b = new[a.alloc] B { v: i };
                destroy[] b;
                let p = alloc_raw<Int>[a.alloc](1usize);
                let f = dyn[a.alloc] || -> Int { i };
                destroy[] f
            };
            destroy a
        }
    }
}
fn main[th: Threads, al: Alloc]() -> Int { with c = C[th, al] { c.get() } }
