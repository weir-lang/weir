// corpus.md §5.K.100 A-par-arena-alloc-outside ✅ R-Par: R-par-finally-arena-new with the box made before the `par`, whose branches only read it
// The allocation writes the arena's allocator state before the threads start; reading the box is no write of it (value 0).
//~ OUTCOME value 0
effect E { tail op get() -> Int; }
struct B: forget copy { v: Int }
handler C[th: Threads, al: Alloc] for E shared cross {
    tail get() { 0 }
    finally {
        let a = arena[al]();
        with a {
            let b = new[a.alloc] B { v: 7 };
            let c = atomic(0);
            par[th] i in 0..2 { atomic_store(&c, b.v, SeqCst) };
            destroy[] b
        };
        destroy a
    }
}
fn main[th: Threads, al: Alloc]() -> Int { with c = C[th, al] { c.get() } }
