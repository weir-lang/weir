// corpus.md §5.D.1 R-identity-struct-at-other-shape ❌ W-Type: `f(b: Box[heap] S<Box[heap] P>)` and `g(xs: Array[1] Box[heap] P)` each handed an `S<Box[a] P>` by value, neither a box nor an array
// Decision 12877 (mutants of the review's diff survived without it). Unchecked, `region-identity` walks a value only at a type of its shape: a struct at a `Box` or an array type is not looked into, so neither arena box is seen and the run ends (value 2).
//~ ERROR W-Type @15
//~ ERROR W-Type @16
//~ UNCHECKED outcome
struct P: forget { x: Int }
struct S<T: forget>: forget { v: T }
fn f(b: Box[heap] S<Box[heap] P>) -> Int { forget b; 1 }
fn g(xs: Array[1] Box[heap] P) -> Int { forget xs; 1 }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let n = with a {
        let s = S<Box[a] P> { v: new[a.alloc] P { x: 1 } };
        let t = S<Box[a] P> { v: new[a.alloc] P { x: 2 } };
        let m = f(s);
        let k = g(t);
        m +% k
    };
    destroy a;
    n
}
