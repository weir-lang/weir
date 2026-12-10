// corpus.md §5.D.1 R-cap-param-effect-region-unbound ❌ W-Name, W-Cap, W-Type
// `go[u: Use<Ref[q] P>]` names a region `q` it does not bind: nothing at a call instantiates it, so neither the capability nor the argument fits (decision 265).
//~ ERROR W-Name @11
//~ ERROR W-Cap @15
//~ ERROR W-Type @15
struct P: forget { x: Int }
effect Use<T: forget> { tail op use_it(v: T) -> Unit; }
handler Deref<r: region>(anchor: Ref[r] P) for Use<Ref[r] P> {
    tail use_it(v: Ref[r] P) { if v.x == 7 { event("seven") } else { event("other") } }
}
fn go[u: Use<Ref[q] P>](p: Ref[q] P) -> Int { u.use_it(p); p.x }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = alloc_ref(a, P { x: 7 });
    with u = Deref(p) { go[u](p) }
}
