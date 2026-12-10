// corpus.md §5.T R-shape-clause-closure-write ❌ R-Loan

// In a clause, calling a closure that writes `self.e` ends a payload borrow of `self.e` (decision 278).
//~ ERROR R-Loan @11
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Str), Empty }
effect E { tail op get() -> Int; }
handler H(mut e: Opt) for E {
    tail get() {
        match &mut self.e {
            Full(p) => { let f = || -> Unit { self.e = Empty }; f(); event(*p) },
            Empty => (),
        };
        0
    }
}
fn main() -> Int {
    with h = H(Full("x")) { h.get() }
}
