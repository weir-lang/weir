// corpus.md §5.D.1 R-cap-param-effect-heap-region ❌ W-Cap, R-UnusedCap
//~ ERROR R-UnusedCap @10
//~ ERROR W-Cap @14
// `go[u: Use<Ref[heap] P>]` names a fixed region: a `Use<Ref[a] P>` capability matches it up to regions but not at `heap` (decision 265).
struct P: forget { x: Int }
effect Use<T: forget> { tail op use_it(v: T) -> Unit; }
handler Deref<r: region>(anchor: Ref[r] P) for Use<Ref[r] P> {
    tail use_it(v: Ref[r] P) { if v.x == 7 { event("seven") } else { event("other") } }
}
fn go[u: Use<Ref[heap] P>]() -> Int { 0 }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = alloc_ref(a, P { x: 7 });
    with u = Deref(p) { go[u]() }
}
