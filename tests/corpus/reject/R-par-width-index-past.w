// corpus.md §5.R.7 R-par-width-index-past ❌ R-EntryFact: A-par-width-field with `i + 1` handed to `slot_of`: the facts bound the branch index below the width, not its successor
//~ ERROR R-EntryFact @8
fn slot_of(i: usize, n: usize) -> Int requires i < n { 1 }
effect Fan { tail op fill() -> Int; }
handler Fanout[th: Threads](out: Atomic[Int], workers: usize) for Fan shared strict cross {
    tail fill() {
        let n = self.workers;
        par[th] i in 0..n { fetch_add(&self.out, slot_of(i +% 1usize, n), SeqCst); () };
        atomic_load(&self.out, SeqCst)
    }
}
fn main[th: Threads]() -> Int { with f = Fanout[th](atomic(0), 2usize) { f.fill() } }
//| fn slot_of(i: usize, n: usize) -> Int requires i < n { 1 }
//| effect Fan { fn fill() -> Int; }
//| handler Fanout(out: Atomic<Int>, workers: usize): shared strict cross for Fan with th: Threads {
//|     fn fill() {
//|         let n = self.workers;
//|         par[th] i in 0..n { self.out.fetch_add(slot_of(i +% 1, n), SeqCst); }
//|         self.out.load(SeqCst)
//|     }
//| }
//| fn main() -> Int with Threads { with Fanout(atomic(0), 2) { fill() } }
