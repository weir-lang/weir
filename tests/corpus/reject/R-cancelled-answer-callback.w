// corpus.md §5.D.1 R-cancelled-answer-callback ❌ W-Type (R-Clause clause 13): a callback handed a capability may suspend on it as cleanup, which its type does not say
// `run` hands `e` to `f`; that `f` suspends on it in a guard is seen only where the closure is written.
//~ ERROR W-Type @21
//~ UNCHECKED ill-formed
effect E { once op a() -> Unit; linear op b() -> Unit; }
fn run[e: E](f: fn[x: E any]() -> Unit) -> Unit { f[e]() }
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
    with h = H(queue(), queue()) { run[h](fn[x: E any] || -> Unit { x.a() on_abort { x.b() } }); 1 }
}
