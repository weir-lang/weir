// corpus.md §5.L.4 R-clause-store-local-alias ❌ R-Store

// As R-clause-store-local through `let a = dst`: the store lands in the parameter's referent whichever copy of the borrow it goes through (decision 277). Borrow-liveness monitor.
//~ ERROR R-Store @8
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
effect Put { tail op put(dst: &mut S, v: Int) -> Unit; }
handler H for Put { tail put(dst: &mut S, v: Int) { let a = dst; a.r = &v; } }
fn main() -> Int {
    let z = 0;
    let s = S { r: &z };
    with h = H { h.put(&mut s, 5); *s.r }
}
