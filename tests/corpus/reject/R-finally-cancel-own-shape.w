// corpus.md §5.K.80 R-finally-cancel-own-shape ❌ R-Escape: R-finally-resume-own-shape with `cancel k`: the cancelled body's cleanup, its `on_abort` guard, performs `h.clear()`
// Found with R-finally-resume-own-shape (decision 940): `cancel` drives the body's cleanup on this frame, which may enter the own instance (R-Loan clause 6), and the write of its `mut` fields was applied only where the own capability was entered. `finally[c]` binds the own capability and does not use it. Shape monitor.
//~ ERROR R-Escape @11
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
effect E { once op park() -> Unit; tail op clear() -> Unit; }
handler H(mut e: Opt, mut q: Queue[Unit, once]) for E shared {
    once park() cont k { push(self.q, k); 0 }
    tail clear() { self.e = Empty }
    finally[c] {
        match &self.e { Full(p) => { let k = pop(self.q); cancel k; let v = *p; () }, Empty => () };
        drop_empty(self.q)
    }
}
fn main() -> Int { with h = H(Full(4), queue()) { h.park() on_abort { h.clear() }; 1 } }
