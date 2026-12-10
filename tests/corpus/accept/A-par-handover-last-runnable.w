// corpus.md §5.K.203 A-par-handover-last-runnable ✅ §4 scheduler: a thread that ends hands over to the last runnable thread unless a choice picks an earlier one, and the choice ranges over every runnable thread
// (kills `src/interp/sched.rs:348:78: delete ! in M<'a, 'p, 't>::each_runnable_other`; decision 6334) Three `par` branches each take the next rank; on the default path branch 0 runs first and, as it ends, branches 1 and 2 are runnable: the default hands over to branch 2 (rank 1, then branch 1 rank 2, `value 21`) and the `Schedule` choice also to branch 1 (`value 12`). A count of runnable threads that stopped at the first would offer one and hand over to branch 1. Branch 1 or 2 may also take rank 0, by the preemption at the `par`'s start, as an OS thread may (`value 102`, `120`, `201`, `210`; decision 6620).
//~ OUTCOME value 21
//~ OUTCOMES value 12 | value 21 | value 102 | value 120 | value 201 | value 210
effect Nop {
    tail op nop() -> Unit;
}
handler Three[th: Threads](s: Slots[Unit, once], n: &Atomic[Int], got: &Atomic[Int]) for Nop shared strict cross {
    tail nop() { () }
    finally {
        par[th] i in 0..3 {
            let r = fetch_add(self.n, 1, SeqCst);
            let w = if i == 0 { 100 } else if i == 1 { 10 } else { 1 };
            let o = fetch_add(self.got, w *% r, SeqCst);
            ()
        };
        slot_drop(self.s)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let n = atomic(0);
    let got = atomic(0);
    with t = Three[th](slots[al](), &n, &got) { t.nop() };
    atomic_load(&got, SeqCst)
}
