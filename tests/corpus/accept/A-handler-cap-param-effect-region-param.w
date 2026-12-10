// corpus.md §5.D.1 A-handler-cap-param-effect-region-param ✅ R-Home
// `Keep<s: region>[u: Use<Ref[s] P>](v: Ref[s] P)` installed with a `Use<Ref[a] P>` capability: the `with` instantiates `s` from the capability, and `finally` performs `u.use_it(self.v)` at `Ref[a] P` (decision 265; before it, W-Cap).
//~ OUTCOME value 0
//~ TRACE seven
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
    let p = alloc_ref(a, P { x: 7 });
    with u = Deref(p) {
        with h = Keep[u](p) { 0 }
    }
}
