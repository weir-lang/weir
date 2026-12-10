// corpus.md §5.S.2 A-handle-mut-closure-assign-payload-in-place ✅ value 5: R-handle-mut-closure-assign-then-write with the `Int` in the payload, written in place, `(*x.h).v = 5`
// A handle's payload is written in place through any copy (decision 82; decision 7713).
//~ OUTCOME value 5
struct S2: forget { v: Int }
struct S: forget { h: &Rc[heap] S2 }
fn f(x: S) -> Int {
    let mzf1 = || -> Unit { x.h = x.h; };
    mzf1();
    (*x.h).v = 5;
    (*x.h).v
}
fn main[al: Alloc]() -> Int {
    let b = rc[al](S2 { v: 0 });
    let v = f(S { h: &b });
    destroy b;
    v
}
