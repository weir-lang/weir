// corpus.md §5.D.1 R-cancelled-answer-dyn ❌ W-Type (R-Clause clause 13): a `dyn` box handed a capability may suspend on it as cleanup, as a callback may
// As R-cancelled-answer-callback, with the closure boxed.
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
fn main[al: Alloc]() -> Int {
    with h = H(queue(), queue()) {
        let d = dyn[al] fn[x: E any, m: Alloc] || -> Unit { x.a() on_abort { x.b() } };
        d[h, al]() on_abort { destroy[al] d };
        destroy[al] d;
        1
    }
}
