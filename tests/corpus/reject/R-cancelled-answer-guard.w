// corpus.md §5.D.1 R-cancelled-answer-guard ❌ W-Type (R-Clause clause 13): a body cancelled while its guard suspends ends with no value, so `resume` of that suspension has none to give an `Int`
// `finally` cancels the body at `a`, whose guard suspends at `b`, then resumes the guard and reads the value of a body that has none.
//~ ERROR W-Type @20
//~ UNCHECKED ill-formed
effect E { once op a() -> Unit; linear op b() -> Unit; }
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
    with h = H(queue(), queue()) { h.a() on_abort { h.b() }; 1 }
}
