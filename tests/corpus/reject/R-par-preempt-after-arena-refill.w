// corpus.md §5.K.51 R-par-preempt-after-arena-refill ❌ R-Linear: R-par-preempt-three-branches after an arena took a chunk from its backing: the nested run of the backing's `alloc` ends, so the scheduler preempts `par` branches again
// (killed `call_nested`'s `self.nested -= 1` before decision 11410 made each nested run a frame of the driver)
//~ ERROR R-Linear @16
//~ UNCHECKED violation linear
effect E { tail op run() -> Int; }
handler C[th: Threads, al: Alloc] for E shared cross {
    tail run() {
        let a = arena[al]();
        let r = alloc_ref(a, 1);
        let c = atomic(0);
        par[th] i in 0..3 {
            if i == 0 {
                atomic_store(&c, 1, SeqCst);
                atomic_store(&c, 0, SeqCst)
            } else if atomic_load(&c, SeqCst) == 1 {
                let t: Slots[Unit, once] = slots[al]();
                ()
            } else {
                ()
            }
        };
        destroy a;
        atomic_load(&c, SeqCst)
    }
}
fn main[th: Threads, al: Alloc]() -> Int { with c = C[th, al] { c.run() } }
