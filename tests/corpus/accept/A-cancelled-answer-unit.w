// corpus.md §5.D.1 A-cancelled-answer-unit ✅ R-Clause clause 13: under a handler that may cancel, a body whose cleanup suspends on it answers `()`, and one whose cleanup does not may answer an `Int`
// `H` resumes the guard it kept, whose unwind ends with `()`. `Drop` cancels a body that suspends on nothing as cleanup, and its clause gives the value.
//~ OUTCOME value 7
//~ TRACE cancelled, cleaned, dropped
effect E { once op a() -> Unit; linear op b() -> Unit; }
handler H(mut p: Queue[Unit, once], mut q: Queue[Unit, linear]) for E {
    once a() cont k { push(self.p, k) }
    linear b() cont k { push(self.q, k) }
    finally {
        let k = pop(self.p);
        cancel k;
        event("cancelled");
        let j = pop(self.q);
        resume j(());
        drop_empty(self.p);
        drop_empty(self.q)
    }
}
handler Drop() for E {
    once a() cont k { cancel k; 7 }
    linear b() cont k { resume k(()) }
}
fn main() -> Int {
    with h = H(queue(), queue()) { h.a() on_abort { h.b(); event("cleaned") } };
    with d = Drop() { d.b(); d.a() on_abort { event("dropped") }; 1 }
}
