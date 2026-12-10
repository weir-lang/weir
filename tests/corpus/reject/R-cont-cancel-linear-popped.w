// corpus.md §5.L.5 R-cont-cancel-linear-popped ❌ R-Conform

// `finally` cancels a continuation a `linear` clause parked; the body kept linear `l` unguarded across that op, which has no A edge (linear monitor).
//~ ERROR R-Conform @9
//~ UNCHECKED violation linear
effect Park { linear op park() -> Unit; }
handler Sched(mut q: Queue[Unit, linear]) for Park {
    linear park() cont k { push(self.q, k) }
    finally { let k = pop(self.q); cancel k; drop_empty(self.q) }
}
struct L: linear { n: Int }
fn main() -> Unit { with s = Sched(queue()) { let l = L { n: 1 }; s.park(); discard l } }
//| handler Sched(q: Queue[Unit, linear]) for Park {
//|     linear park() cont k { push(self.q, k) }
//|     finally { let k = pop(self.q); cancel k; drop_empty(self.q) }
//| }
