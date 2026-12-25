// corpus.md §5.K.22 A-shape-clause-closure-writes-local ✅ R-shape-clause-closure-write's neighbour: the closure writes the clause's local `n`, not `self`, so the payload borrow of `self.e` stays valid (decision 278; value 1, trace `x`)
//~ OUTCOME value 1
//~ TRACE x
enum Opt: forget copy { Full(Str), Empty }
effect E { tail op get() -> Int; }
handler H(mut e: Opt) for E {
    tail get() {
        let n = 0;
        match &mut self.e {
            Full(p) => { let f = || -> Unit { n = 1 }; f(); event(*p) },
            Empty => (),
        };
        n
    }
}
fn main() -> Int {
    with h = H(Full("x")) { h.get() }
}
