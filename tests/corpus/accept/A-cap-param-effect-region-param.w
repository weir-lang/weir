// corpus.md §5.D.1 A-cap-param-effect-region-param ✅ R-Home
// `go<q: region>[u: Use<Ref[q] P>]` is given a `Use<Ref[a] P>` capability: the call instantiates `q` from the capability's effect arguments as from a value argument's type. Before decision 265 capability effects were matched as strings, so `Use<Ref[q] P>` never met `Use<Ref[a] P>` (W-Cap, a wrong rejection).
//~ OUTCOME value 7
//~ TRACE seven
struct P: forget { x: Int }
effect Use<T: forget> { tail op use_it(v: T) -> Unit; }
handler Deref<r: region>(anchor: Ref[r] P) for Use<Ref[r] P> {
    tail use_it(v: Ref[r] P) { if v.x == 7 { event("seven") } else { event("other") } }
}
fn go<q: region>[u: Use<Ref[q] P>](p: Ref[q] P) -> Int { u.use_it(p); p.x }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = alloc_ref(a, P { x: 7 });
    with u = Deref(p) { go[u](p) }
}
