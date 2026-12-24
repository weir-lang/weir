// corpus.md §5.D.1 R-cancelled-answer-finally ❌ W-Type (R-Clause clause 13): the cleanup of a cancelled body is also a `finally` the unwind crosses
// As R-cancelled-answer-guard, the suspension in the `finally` of a `with` inside the body.
//~ ERROR W-Type @22
//~ UNCHECKED ill-formed
effect E { once op a() -> Unit; linear op b() -> Unit; }
effect F { }
handler G[e: E] for F { finally { e.b(); event("cleaned") } }
handler H(mut p: Queue[Unit, once], mut q: Queue[Unit, linear]) for E {
    once a() cont k { push(self.p, k); 5 }
    linear b() cont k { push(self.q, k); 6 }
    finally {
        let k = pop(self.p);
        cancel k;
        let j = pop(self.q);
        let z: Int = resume j(());
        if z == 7 { event("seven") } else { event("other") };
        drop_empty(self.p);
        drop_empty(self.q)
    }
}
fn main() -> Int {
    with h = H(queue(), queue()) { with g = G[h] { h.a(); 1 } }
}
