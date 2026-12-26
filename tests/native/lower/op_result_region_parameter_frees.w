// Decision 3000: a handler's region parameter is what its installation fixes it to, so the op
// result of `P<r: region>[a1:
// Replaces tests/native.rs `op_result_region_parameter_frees`.
struct V: forget { x: Int }
effect MkAt<S> { tail op mk() -> S; }
handler P<r: region>[a1: Alloc[r]] for MkAt<Box[r] V> { tail mk() { new[a1] V { x: 5 } } }
fn main[al: Alloc]() -> Int {
    let p = with h = P[al] { h.mk() };
    let n = p.x;
    destroy p;
    n
}

//> outcome: value 5
//> trace:
