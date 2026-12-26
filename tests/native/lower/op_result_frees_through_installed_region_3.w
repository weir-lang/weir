// A user handler's op result is typed through the regions its installation fixed (R-Home
// clauses 4, 14), so a `Box[_]` result of an instance installed with an arena's `alloc` is the
// arena's, and its `destroy` frees nothing.
// Replaces tests/native.rs `op_result_frees_through_installed_region`.
handler Fwd[m: Mk] for Mk { tail mk() { m.mk() } }
struct V: forget { x: Int }
effect Mk { tail op mk() -> Box[_] V; }
handler H[a1: Alloc] for Mk { tail mk() { new[a1] V { x: 5 } } }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = with a { with h = H[a.alloc] { with f = Fwd[h] { f.mk() } } };
    let n = p.x;
    destroy p;
    destroy a;
    n
}

//> outcome: value 5
//> trace:
