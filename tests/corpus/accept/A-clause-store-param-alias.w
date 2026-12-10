// corpus.md §5.L.4 A-clause-store-param-alias ✅ A clause stores its `&Int` parameter through a copy of its `&mut` one

// `let a = dst; a.r = src`: what lands in `dst`'s referent borrows the perform site's storage, which outlives the clause (decision 277). Value 7.
//~ OUTCOME value 7
struct S: forget { r: &Int }
effect Put { tail op put(dst: &mut S, src: keep &Int) -> Unit; }
handler H for Put { tail put(dst: &mut S, src: &Int) { let a = dst; a.r = src; } }
fn main() -> Int {
    let z = 0;
    let w = 7;
    let s = S { r: &z };
    with h = H { h.put(&mut s, &w); *s.r }
}
