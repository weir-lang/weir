// corpus.md §5.K.208 R-linear-finally-that-leaves-both-queues ❌ R-Linear: `finally` resumes one continuation and leaves the rest of both queues; the answers are of the type the clauses end in, an `Int`, and are no fault
// Found by breaking the self-hosted check: with a mutant of `driven` (cancelled.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Linear @10
//~ UNCHECKED outcome
effect E { once op a() -> Unit; linear op b() -> Unit; }
fn clean[e: E](f: fn() -> Unit) -> Unit { e.a() on_abort { f() } }
handler H(mut p: Queue[Unit, once], mut q: Queue[Unit, linear]) for E {
    once a() cont k { push(self.p, k); 5 }
    linear b() cont k { push(self.q, k); 6 }
    finally {
        let j = pop(self.q);
        let z: Int = resume j(());
    }
}
fn main() -> Int {
    with h = H(queue(), queue()) { clean[h](|| -> Unit { h.b() }); 1 }
}
