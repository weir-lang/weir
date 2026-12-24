// corpus.md §5.D.1 R-cancelled-answer-op-callback ❌ W-Type (R-Clause clause 13, R-Envelope clause 5): a clause may call an op's callback declared to take no A edge as cleanup, so all the closure given for it suspends on is
// `g`'s clause waits on `h`, and its guard runs the closure, which suspends on `h` too.
//~ ERROR W-Type @22
//~ UNCHECKED ill-formed
effect E { once op a() -> Unit; linear op b() -> Unit; }
effect R { once op rn(f: fn() -> Unit within edges {S}) -> Unit; }
handler G[e: E] for R shared { once rn(f: fn() -> Unit within edges {S}) cont k { e.a() on_abort { f(); cancel k }; resume k(()) } }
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
    with h = H(queue(), queue()) { with g = G[h] { g.rn(|| -> Unit { h.b() }); 1 } }
}
