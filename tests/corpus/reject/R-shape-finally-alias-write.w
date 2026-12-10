// corpus.md §5.T R-shape-finally-alias-write ❌ R-Loan
// In `finally`, a write through `q = &mut self.e` ends a payload borrow of `self.e`.
//~ ERROR R-Loan @12
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Str), Empty }
effect E { tail op get() -> Int; }
handler H(mut e: Opt) for E {
    tail get() { 0 }
    finally {
        let q = &mut self.e;
        match &mut self.e {
            Full(p) => { *q = Empty; event(*p) },
            Empty => (),
        }
    }
}
fn main() -> Int {
    with h = H(Full("x")) { h.get() }
}
