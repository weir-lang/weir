// corpus.md §5.K.80 R-finally-resume-own-shape ❌ R-Escape: a `shared` handler's `finally` holds a payload borrow of `self.e` across `resume k`, whose body performs `h.clear()`, replacing `self.e`
// Found by the R-ShapeStable attempt (decision 941), asking which uses enter the own instance (R-Loan clause 6); present at 9b2c5c14. `resume` and `cancel` in `finally` are uses of the own instance, but the write of its `mut` fields was applied only where the own capability was entered (`finally[c]`), and this `finally` has no binder. Shape monitor.
//~ ERROR R-Escape @11
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
effect E { once op park() -> Unit; tail op clear() -> Unit; }
handler H(mut e: Opt, mut q: Queue[Unit, once]) for E shared {
    once park() cont k { push(self.q, k); 0 }
    tail clear() { self.e = Empty }
    finally {
        match &self.e { Full(p) => { let k = pop(self.q); let r = resume k(()); let v = *p; () }, Empty => () };
        drop_empty(self.q)
    }
}
fn main() -> Int { with h = H(Full(4), queue()) { h.park(); h.clear(); 1 } }
