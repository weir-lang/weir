// corpus.md §5.K.33 R-call-heap-slot-arena-box ❌ W-Type: a `Box[a] P` is no `Box[heap] P`, though the callee has a region parameter
// (kills `src/check/calls.rs:1880:66: replace && with || in Checker<'p>::check_fn_call`) only a region parameter's own slot (or `_`) is fixed by an argument; `heap` stays `heap`.
//~ ERROR W-Type @10
struct P: forget { x: Int }
fn f<r: region>(b: &Box[heap] P, c: &Box[r] P) -> Int { b.x +% c.x }
fn main[al_b: Alloc]() -> Int {
    let a = arena[al_b]();
    let v = with a {
        let b = new[a.alloc] P { x: 1 };
        let n = f(&b, &b);
        forget b;
        n
    };
    destroy a;
    v
}
