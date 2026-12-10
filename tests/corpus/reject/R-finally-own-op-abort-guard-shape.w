// corpus.md §5.K.80 R-finally-own-op-abort-guard-shape ❌ R-Escape: R-finally-own-op-shape with the perform inside a callee that then aborts to a `with` in `finally`, whose guard reads `*p`
// Found by the R-Loan attempt (decision 846), probing whether a point's own entry is applied before its abort paths; present at 4c08478e. `f[c, t]()` enters the own capability, whose clause replaces `self.e`, then throws to `Catch`: the guard runs after the clause wrote, so `p` is a borrow into a dead `Full` payload. The own instance's entry was applied after the point's abort paths, which ran the guard on a state where `self.e` was still `Full` (decision 844). Shape monitor.
//~ ERROR R-Escape @16
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
effect E { tail op clear() -> Unit; }
effect T { raise op throw() -> Unit; }
handler Catch for T { raise throw() { () } }
fn f[c: E, t: T]() -> Unit { c.clear(); t.throw() }
handler H(mut e: Opt) for E shared {
    tail clear() { self.e = Empty }
    finally[c] {
        with t = Catch {
            match &self.e {
                Full(p) => {
                    f[c, t]() on_abort { let v = *p; () };
                    ()
                },
                Empty => ()
            }
        }
    }
}
fn main() -> Unit { with h = H(Full(4)) { () } }
