// corpus.md §5.D.1 R-handler-cap-param-effect-region-mismatch ❌ R-Home
//~ ERROR R-Home @20
// `Keep<s>[u: Use<Ref[s] P>](v: Ref[s] P)`: the capability fixes `s` to `a`, and `o`, a `Ref[b] P` for the field naming `s`, is R-Home at the `with` (decision 265; W-Type before decision 3020).
struct P: forget { x: Int }
effect Use<T: forget> { tail op use_it(v: T) -> Unit; }
handler Deref<r: region>(anchor: Ref[r] P) for Use<Ref[r] P> {
    tail use_it(v: Ref[r] P) { if v.x == 7 { event("seven") } else { event("other") } }
}
effect Rd { tail op read() -> Int; }
handler Keep<s: region>[u: Use<Ref[s] P>](v: Ref[s] P) for Rd {
    tail read() { 0 }
    finally { u.use_it(self.v) }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = arena[al]();
    let p = alloc_ref(a, P { x: 7 });
    let o = alloc_ref(b, P { x: 5 });
    with u = Deref(p) {
        with h = Keep[u](o) { 0 }
    }
}
//~ UNCHECKED violation region-identity
