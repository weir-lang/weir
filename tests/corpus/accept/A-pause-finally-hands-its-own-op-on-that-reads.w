// corpus.md §5.J A-pause-finally-hands-its-own-op-on-that-reads ✅ a `finally` gives its own capability to a function that performs only its `tail` op
// An edge to it would find no delimiter (R-Conform).
//~ OUTCOME value 3
effect P { once op park() -> Unit; tail op clear() -> Unit; }
fn g[p: P]() -> Unit { p.clear() }
handler K(mut n: Int, mut q: Queue[Unit, once]) for P shared {
    once park() cont k { push(self.q, k) }
    tail clear() { self.n = 0 }
    finally[p] {
        let k = pop(self.q);
        g[p]();
        resume k(());
        drop_empty(self.q)
    }
}
fn main() -> Int { with p = K(1, queue()) { p.park() }; 3 }
