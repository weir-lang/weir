// corpus.md §5.L.4 R-store-param-through-helper ❌ R-Store

// `outer(m: &mut S)` passes `m` and `&t` to `set`, which stores `&t` into what `m` refers to: the caller's `s` (borrow-liveness monitor). `set` stores `&t` into what `m` refers to; that lands in the caller's `s` (decision 46 through a callee).
//~ ERROR R-Store @8
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
fn set(d: &mut S, v: &Int) -> Unit { d.r = v; }
fn outer(m: &mut S) -> Unit { let t = 5; set(m, &t) }
fn main() -> Int {
    let z = 0;
    let s = S { r: &z };
    outer(&mut s);
    *s.r
}
//| fn outer(m: &mut S) -> Unit { let t = 5; set(m, &t) }
