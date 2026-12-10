// corpus.md §5.K.100 R-par-finally-arena-new ❌ R-Par: two `par` branches in a `finally` box through one arena's `alloc`: each bumps the arena's allocator state, which the branches share
// The reproducer of decision 774: `new[a.alloc]` performs `alloc` on the arena's own capability, which writes its bump pointer as `alloc_ref(a, …)` does, but only `alloc_ref`, `leak_ref`, `gen_new` and `rc` counted that as a region write. Natively `weir build --tsan` reported a race in `weir_rt_arena_refill`.
//~ ERROR R-Par @12
//~ UNCHECKED violation data-race
effect E { tail op get() -> Int; }
struct B: forget { v: Int }
handler C[th: Threads, al: Alloc] for E shared cross {
    tail get() { 0 }
    finally {
        let a = arena[al]();
        with a {
            par[th] i in 0..2 { let b = new[a.alloc] B { v: i }; destroy[] b }
        };
        destroy a
    }
}
fn main[th: Threads, al: Alloc]() -> Int { with c = C[th, al] { c.get() } }
//| handler C: shared cross for E with th: Threads, Alloc {
//|     finally { let a = arena(); with a { par[th] i in 0..2 { let b = new B { v: i }; } } }
//| }   // R-Par: each branch's `new` bumps `a`'s allocator
