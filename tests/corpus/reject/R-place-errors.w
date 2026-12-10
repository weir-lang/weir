// corpus.md §5.M.1 R-place-errors ❌ W-Name, W-Type

// Places: a handler field that does not exist, a field of a scalar, a missing struct
// field, a dereference of a non-place and of a scalar, a field of a scalar temporary.
//~ ERROR W-Name @15
//~ ERROR W-Type @20
//~ ERROR W-Name @21
//~ ERROR W-Type @22
//~ ERROR W-Type @23
//~ ERROR W-Type @24
//~ ERROR W-Name @25
//~ UNCHECKED ill-formed
struct P: forget { x: Int }
effect Get { tail op get() -> Int; }
handler H(n: Int) for Get { tail get() { self.zz } }
fn one() -> Int { 1 }
fn main() -> Int {
    let x = 1;
    let p = P { x: 1 };
    let a = x.f;
    let b = p.zz;
    let c = *(1 +% 1);
    let d = *x;
    let e = one().f;
    p.zz = 2;
    with g = H(1) { g.get() }
}
