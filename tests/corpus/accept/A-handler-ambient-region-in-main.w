// corpus.md §5.D.1 A-handler-ambient-region-in-main ✅ R-Home
// A-cap-param-effect-region-param with the ambient `_` for the region parameters (the metamorphic suite's region instantiation): `with u = Deref(p)` in `main` instantiates `Deref`'s `_` at `a`, from `p`, so `u` is a `Use<Ref[a] P>`. The handler's signature is read in the handler's context, where `_` is not `main`'s `heap`; the first cut of decision 334 read it in `main`'s, and `go[u](p)` was R-Home (a wrong rejection).
//~ OUTCOME value 7
//~ TRACE seven
struct P: forget { x: Int }
effect Use<T: forget> { tail op use_it(v: T) -> Unit; }
handler Deref(anchor: Ref[_] P) for Use<Ref[_] P> {
    tail use_it(v: Ref[_] P) { if v.x == 7 { event("seven") } else { event("other") } }
}
fn go[u: Use<Ref[_] P>](p: Ref[_] P) -> Int { u.use_it(p); p.x }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = alloc_ref(a, P { x: 7 });
    with u = Deref(p) { go[u](p) }
}
