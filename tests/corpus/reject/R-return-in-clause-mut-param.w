// corpus.md §5.U R-return-in-clause-mut-param ❌ R-Store
//~ ERROR R-Store @8
//~ UNCHECKED violation borrow-liveness

// A clause stores a borrow of its parameter `v` through `&mut S` parameter `dst` and `return`s early: `return` joins `clause_escape`'s exits and reports R-Store at the store.
struct S: forget { r: &Int }
effect Put { tail op put(dst: &mut S, v: Int) -> Unit; }
handler H for Put { tail put(dst: &mut S, v: Int) { dst.r = &v; return () } }
fn main() -> Int {
    let z = 0;
    let s = S { r: &z };
    with h = H { h.put(&mut s, 5); *s.r }
}
