// corpus.md §5.K.34 R-closure-repoint-state-part ❌ R-Loan: as R-closure-repoint-callee-part, the place lent a field of the handler's state
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
struct T: forget { x: Int }
struct S: forget { f: T }
struct R: forget { s: S, k: Int }
fn get(w: &mut R) -> &mut T { &mut (*w).s.f }
fn ap(f: fn() -> Int) -> Int { f() }
effect E { tail op go() -> Int; }
handler H(mut b: R) for E { tail go() {
    let a = T { x: 1 }; let r = &mut a;
    let f = || -> Int { let s = &self.b.s.f.x; (*r).x = 5;
        *s };
    r = get(&mut self.b);
    ap(f) } }
fn main() -> Int { with h = H(R { s: S { f: T { x: 2 } }, k: 0 }) { h.go() } }
