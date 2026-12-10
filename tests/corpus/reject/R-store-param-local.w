// corpus.md §5.K.10 R-store-param-local ❌ R-Store

// `fn h(q: Int, s: &mut S) -> Int { s.r = &q; 0 }` leaves the caller's `S` borrowing `h`'s parameter (borrow-liveness monitor).
//~ ERROR R-Store @8
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
fn h(q: Int, s: &mut S) -> Int {
    if q <= 1 { () } else { s.r = &q; };
    0
}
fn main() -> Int {
    let b = 2;
    let s = S { r: &b };
    let v = h(5, &mut s);
    *s.r
}
