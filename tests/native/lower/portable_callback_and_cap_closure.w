// A portable callback parameter, and a let-bound capability-parameterised closure.
// Replaces tests/native.rs `portable_callback_and_cap_closure_differential`.
struct Num: forget { v: Int }
fn run_port(f: fn(Int) -> Int within edges {A} portable, x: Int) -> Int {
    f(x) +% f(x +% 1)
}
fn main[al: Alloc]() -> Int {
    let mk = for<r: region>[a: Alloc[r]] |n: Int| -> Box[r] Num {
        new[a] Num { v: n *% 2 }
    };
    let s = arena[al]();
    let v = with s {
        let b = mk[s.alloc](10);
        let n = b.v;
        destroy b;
        n
    };
    let k = 5;
    run_port(|x: Int| -> Int { x +% k }, v)
}

//> outcome: value 51
//> trace:
