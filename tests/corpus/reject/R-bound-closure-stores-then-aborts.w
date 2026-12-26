// corpus.md §5.K.207 R-bound-closure-stores-then-aborts ❌ R-Bound: a closure called by name stores a borrow of a parameter through another and then aborts out of the function
// An abort that leaves a closure's body leaves the function with what the body stored (R-Store clause 6).
//~ ERROR R-Bound @12
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
fn h[t: Throw](q: Int, s: &mut S) -> Int { { let zf9 = || -> Unit { if q <= 1 { () } else { s.r = &q; t.throw("x") }; () }; zf9() };
    0
}
fn main() -> Int {
    let b = 2;
    let s = S { r: &b }; { let zf9 = || -> Unit { with c = Catch { h[c](5, &mut s); () }; () }; zf9() };
    *s.r
}

