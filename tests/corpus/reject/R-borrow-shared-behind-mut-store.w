// corpus.md §5.K.22 R-borrow-shared-behind-mut-store ❌ W-Type, R-Escape
// As R-borrow-shared-arg-store one `&mut` further out: `m.s.r = x` crosses `&mut W`, then the shared `&S` in `W.s`, which makes the storage read-only (decision 301). Borrow-liveness monitor.
//~ ERROR W-Type @9
//~ ERROR R-Escape @18
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
struct W: forget { s: &S }
fn peek(m: &mut W, x: &Int) -> Int {
    m.s.r = x;
    *m.s.r
}
fn main() -> Int {
    let outer = 1;
    let s = S { r: &outer };
    let w = W { s: &s };
    let n = {
        let inner = 2;
        peek(&mut w, &inner)
    };
    *s.r
}
