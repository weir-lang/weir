// corpus.md §5.D.1 R-cancelled-answer-callee ❌ W-Type (R-Clause clause 13): a callee whose cleanup suspends on the handler it is handed leaves the `with` that hands it no value
// `guarded`'s summary says its cleanup may suspend on `e`.
//~ ERROR W-Type @21
//~ UNCHECKED ill-formed
effect E { once op a() -> Unit; linear op b() -> Unit; }
fn guarded[e: E]() -> Unit { e.a() on_abort { e.b() } }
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
    with h = H(queue(), queue()) { guarded[h](); 1 }
}
