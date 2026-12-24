// corpus.md §5.K.34 R-closure-repoint-struct-state ❌ R-Loan: as R-closure-repoint-struct, re-pointed to a field of the handler's state
//~ ERROR R-Loan @13
// The unit's state is a place the `&mut` in the struct may have been given.
//~ UNCHECKED violation frozen-referent
struct B: forget { len: Int, q: Int }
struct M: forget { m: &mut B, k: Int }
fn ap(f: fn() -> Int) -> Int { f() }
effect E { tail op go() -> Int; }
handler H(mut b: B) for E {
    tail go() {
        let a = B { len: 1, q: 0 };
        let rs = M { m: &mut a, k: 0 };
        let f = || -> Int { let s = &self.b.len; (*rs.m).len = 5; *s };
        rs.m = &mut self.b;
        ap(f)
    }
}
fn main() -> Int { with h = H(B { len: 2, q: 0 }) { h.go() } }
