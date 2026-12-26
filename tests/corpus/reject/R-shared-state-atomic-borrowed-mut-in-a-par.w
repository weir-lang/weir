// corpus.md §5.K.208 R-shared-state-atomic-borrowed-mut-in-a-par ❌ R-SharedState, R-Par: `fetch_add(&mut self.out, …)` borrows `&mut` a field that `Fanout` does not declare `mut`; the branches of the `par` share what it writes besides (R-Par)
// Found by breaking the self-hosted check: with a mutant of `operand` (place.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Par @9
//~ ERROR R-SharedState @9
//~ UNCHECKED outcome
const W: Int = 3;
effect Fan { tail op fill() -> Int; }
handler Fanout[th: Threads](out: Atomic[Int]) for Fan shared strict cross {
    tail fill() { par[th] i in 0..W { fetch_add(&mut self.out, i, SeqCst); }; 0 }
}
fn main[th: Threads]() -> Int { with f = Fanout[th](atomic(0)) { f.fill() } }
