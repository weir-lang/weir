// corpus.md §5.K.22 R-borrow-shared-behind-box-store ❌ W-Type
// As R-borrow-shared-arg-store through a box: `w.b.r = x` reaches the box through the shared `&W`, so the boxed `S` is read-only too (decision 301). Borrow-liveness monitor.
//~ ERROR W-Type @8
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
struct W: forget { b: Box[home] S }
fn peek(w: &W, x: &Int) -> Int {
    w.b.r = x;
    *w.b.r
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let outer = 1;
    let w: W[a] = with a { W { b: new[a.alloc] S { r: &outer } } };
    let n = {
        let inner = 2;
        peek(&w, &inner)
    };
    let v = *w.b.r;
    destroy w;
    v
}
