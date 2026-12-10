// corpus.md §5.R.7 A-par-width-field ✅ A `par` width read from a `usize` handler field: the branch index is a `usize` with `0 <= i < n` as facts, which discharge `slot_of`'s `requires i < n`

// Two workers, the count `main` supplies; each branch adds 1, so the read after the join is 2 on every path. The index has the width's type, so no conversion is written or trapped.
//~ OUTCOME value 2
//~ EVERY value 2
fn slot_of(i: usize, n: usize) -> Int requires i < n { 1 }
effect Fan { tail op fill() -> Int; }
handler Fanout[th: Threads](out: Atomic[Int], workers: usize) for Fan shared strict cross {
    tail fill() {
        let n = self.workers;
        par[th] i in 0..n { fetch_add(&self.out, slot_of(i, n), SeqCst); () };
        atomic_load(&self.out, SeqCst)
    }
}
fn main[th: Threads]() -> Int { with f = Fanout[th](atomic(0), 2usize) { f.fill() } }
//| fn slot_of(i: usize, n: usize) -> Int requires i < n { 1 }
//| effect Fan { fn fill() -> Int; }
//| handler Fanout(out: Atomic<Int>, workers: usize): shared strict cross for Fan with th: Threads {
//|     fn fill() {
//|         let n = self.workers;
//|         par[th] i in 0..n { self.out.fetch_add(slot_of(i, n), SeqCst); }
//|         self.out.load(SeqCst)
//|     }
//| }
//| fn main() -> Int with Threads { with Fanout(atomic(0), 2) { fill() } }
