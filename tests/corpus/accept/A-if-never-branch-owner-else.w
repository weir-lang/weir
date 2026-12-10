// corpus.md §5.S.1 A-if-never-branch-owner-else ✅ A-if-never-branch-owner with the branches swapped

// Value (). (kills deleting the `(_, Ty::Never)` arm)
//~ OUTCOME value ()
effect Park { once op park() -> Unit; }
handler Sched(mut q: Queue[Unit, once]) for Park {
    once park() cont k { push(self.q, k) }
    finally { let k = if true { pop(self.q) } else { loop { () } }; resume k(()); drop_empty(self.q) }
}
fn main() -> Unit { with s = Sched(queue()) { s.park() } }
