// corpus.md §5.D.1 R-handler-cap-param-effect-ambient-mismatch ❌ R-Home
// `Keep[u: Use<Ref[_] P>](v: Ref[_] P)`: the capability, paired first, fixes the handler's ambient `_` to `a`, so `o` in `b`, a field naming the same slot, is R-Home at the `with` (decision 265; W-Type before decision 3020 instantiated the fields through the one routine a call's arguments go through).
//~ ERROR R-Home @20
struct P: forget { x: Int }
effect Use<T: forget> { tail op use_it(v: T) -> Unit; }
handler Deref<r: region>(anchor: Ref[r] P) for Use<Ref[r] P> {
    tail use_it(v: Ref[r] P) { if v.x == 7 { event("seven") } else { event("other") } }
}
effect Rd { tail op read() -> Int; }
handler Keep[u: Use<Ref[_] P>](v: Ref[_] P) for Rd {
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
