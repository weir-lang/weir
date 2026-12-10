// corpus.md §5.L.4 R-clause-store-local ❌ R-Store

// The clause stores a borrow of its by-value parameter through its `&mut` parameter (borrow-liveness monitor).
//~ ERROR R-Store @8
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
effect Put { tail op put(dst: &mut S, v: Int) -> Unit; }
handler H for Put { tail put(dst: &mut S, v: Int) { dst.r = &v; } }
fn main() -> Int {
    let z = 0;
    let s = S { r: &z };
    with h = H { h.put(&mut s, 5); *s.r }
}
//| handler H for Put { tail put(dst: &mut S, v: Int) { dst.r = &v; } }
