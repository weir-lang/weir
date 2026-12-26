// A closure value a block-like expression's tail is (a block, `unsafe`, `shield`, region
// activation, `with`, a canonical installation) is that literal (W-FnValue, carried as the checker
// carries it): a call of the binding it initialises, or of the callback it is passed as, runs the
// literal's function, stepped where it suspends (seed 468: a `once` clause performed through a
// closure returned from a block segfaulted, called as a plain function).
// Replaces tests/native.rs `closure_value_out_of_block_differential`.
effect Get { once op get() -> Int; }
struct S: forget { r: &Int }
fn id(x: &Int) -> &Int { x }
effect Hold { once op hold(x: &Int) -> Int; }
struct P: forget copy { x: Int }
fn apply(f: fn() -> Int) -> Int { f() }
handler Holdh21 for Hold { once hold(x: &Int) cont k { let v = *x; resume k(v) } }
fn main() -> Int {
    let base1 = 0;
    with c22 = Holdh21 {
        let s24: S = S { r: &base1 };
        let v25 = P { x: 7 };
        let v29 = {
            let v28 = || -> Int { c22.hold(s24.r) };
            v28
        };
        v25.x = apply(v29);
    };
    7
}

//> outcome: value 7
//> trace:
