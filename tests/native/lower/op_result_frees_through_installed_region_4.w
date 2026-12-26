// A user handler's op result is typed through the regions its installation fixed (R-Home
// clauses 4, 14), so a `Box[_]` result of an instance installed with an arena's `alloc` is the
// arena's, and its `destroy` frees nothing.
// Replaces tests/native.rs `op_result_frees_through_installed_region`.
struct V: forget { x: Int }
effect Mk { tail op mk() -> Box[_] V; }
effect MkOnce { once op mk() -> Box[_] V; }
handler R[a1: Alloc] for MkOnce { once mk() cont k { let b = new[a1] V { x: 5 }; resume k(b) } }
handler H[a1: Alloc] for Mk { tail mk() { new[a1] V { x: 5 } } }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = with a { with h = R[a.alloc] { h.mk() } };
    let n = p.x;
    destroy p;
    destroy a;
    n
}

//> outcome: value 5
//> trace:
