// corpus.md §5.D.1 R-cancelled-answer-callback-as-cleanup ❌ W-Type (R-Clause clause 13, R-Envelope clause 5): what a callback suspends on is cleanup where its callee runs it in a guard, handed on or not
//~ ERROR W-Type @23
//~ ERROR W-Type @24
//~ UNCHECKED ill-formed
effect E { once op a() -> Unit; linear op b() -> Unit; }
fn clean[e: E](f: fn() -> Unit) -> Unit { e.a() on_abort { f() } }
fn through[e: E](f: fn() -> Unit) -> Unit { clean[e](|| -> Unit { f() }) }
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
    let a =
        with h = H(queue(), queue()) { clean[h](|| -> Unit { h.b() }); 1 };
    a +% with h = H(queue(), queue()) { through[h](|| -> Unit { h.b() }); 1 }
}
