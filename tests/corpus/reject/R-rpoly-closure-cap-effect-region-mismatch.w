// corpus.md §5.D.1 R-rpoly-closure-cap-effect-region-mismatch ❌ R-Home
//~ ERROR R-Home @15
// A `for<r: region>[u: Use<Ref[r] P>]` closure: the capability fixes `r` to `a`, and the argument is in `b` (decision 265).
struct P: forget { x: Int }
effect Use<T: forget> { tail op use_it(v: T) -> Unit; }
handler Deref<r: region>(anchor: Ref[r] P) for Use<Ref[r] P> {
    tail use_it(v: Ref[r] P) { if v.x == 7 { event("seven") } else { event("other") } }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = arena[al]();
    let p = alloc_ref(a, P { x: 7 });
    let o = alloc_ref(b, P { x: 5 });
    let f = for<r: region>[u: Use<Ref[r] P>] |y: Ref[r] P| -> Int { u.use_it(y); y.x };
    with u = Deref(p) { f[u](o) }
}
//~ UNCHECKED violation region-identity
