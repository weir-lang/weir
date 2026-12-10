// corpus.md §5.L.5 R-cont-push-kind ❌ W-Type

// A `linear` clause pushes its `Cont[Unit, linear]` into a `Queue[Unit, once]`, whose continuations may be cancelled.
//~ ERROR W-Type @7
effect Park { linear op park() -> Unit; }
handler Sched(mut q: Queue[Unit, once]) for Park {
    linear park() cont k { push(self.q, k) }
    finally { let j = pop(self.q); cancel j; drop_empty(self.q) }
}
fn main() -> Unit { with s = Sched(queue()) { s.park() } }
