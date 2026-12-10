// corpus.md §5.S.1 A-if-never-branch-owner ✅ In `finally`, `let k = if false { loop { () } } else { pop(self.q) }`

// a `!` branch does not join its owner, so `k` is `finally`'s own (Owners). Value (). (kills deleting the `(Ty::Never, _)` arm of `if`'s owner join) A `!` branch does not join its owner: `k` is popped from `self.q`, so `finally` owns it (R-ContCapture, Owners).
//~ OUTCOME value ()
effect Park { once op park() -> Unit; }
handler Sched(mut q: Queue[Unit, once]) for Park {
    once park() cont k { push(self.q, k) }
    finally { let k = if false { loop { () } } else { pop(self.q) }; resume k(()); drop_empty(self.q) }
}
fn main() -> Unit { with s = Sched(queue()) { s.park() } }
