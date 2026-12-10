// corpus.md §5.D.1 A-rpoly-closure-cap-effect-region ✅ R-Home
// A `for<r: region>[u: Use<Ref[r] P>]` closure called with a `Use<Ref[a] P>` capability: the call instantiates the binder `r` from the capability (decision 265; before it, W-Cap).
//~ OUTCOME value 7
//~ TRACE seven
struct P: forget { x: Int }
effect Use<T: forget> { tail op use_it(v: T) -> Unit; }
handler Deref<r: region>(anchor: Ref[r] P) for Use<Ref[r] P> {
    tail use_it(v: Ref[r] P) { if v.x == 7 { event("seven") } else { event("other") } }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = alloc_ref(a, P { x: 7 });
    let f = for<r: region>[u: Use<Ref[r] P>] |y: Ref[r] P| -> Int { u.use_it(y); y.x };
    with u = Deref(p) { f[u](p) }
}
