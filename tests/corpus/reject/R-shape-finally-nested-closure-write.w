// corpus.md §5.T R-shape-finally-nested-closure-write ❌ R-Loan

// In `finally`, a closure whose inner closure writes `self.e`: calling the outer one writes it (decision 278).
//~ ERROR R-Loan @12
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Str), Empty }
effect E { tail op get() -> Int; }
handler H(mut e: Opt) for E {
    tail get() { 0 }
    finally {
        match &mut self.e {
            Full(p) => { let f = || -> Unit { let g = || -> Unit { self.e = Empty }; g() }; f(); event(*p) },
            Empty => (),
        }
    }
}
fn main() -> Int {
    with h = H(Full("x")) { h.get() }
}
