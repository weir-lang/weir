// corpus.md §5.K.34 R-closure-repoint-state ❌ R-Loan: as R-closure-repoint-write, the capture re-pointed to a field of the handler's state
//~ ERROR R-Loan @11
// The unit's state is a place the capture may have been given (W-ClosureBorrow clause 7).
//~ UNCHECKED violation frozen-referent
fn ap(f: fn() -> Int) -> Int { f() }
effect E { tail op go() -> Int; }
handler H(mut x: Int) for E {
    tail go() {
        let a = 1;
        let r = &mut a;
        let f = || -> Int { let s = &self.x; *r = 5; *s };
        r = &mut self.x;
        ap(f)
    }
}
fn main() -> Int { with h = H(2) { h.go() } }
