// corpus.md §5.D.1 A-handler-generic-cap-param-region-arg ✅ W-Type
// ScopeProbe W2's shape: `Keep<T>[u: Use<T>] for Fwd<T>` instantiated at `Ref[a] P`, its clause forwarding a `T` to `u`. The clause, in `Keep`'s body instance, sees `u` at `Use<T>` (decision 265; before it, `expected Ref[a] P, found T` in the recheck at the `with`).
//~ OUTCOME value 7
//~ TRACE seven
struct P: forget { x: Int }
effect Use<T: forget> { tail op use_it(v: T) -> Unit; }
handler Deref<r: region>(anchor: Ref[r] P) for Use<Ref[r] P> {
    tail use_it(v: Ref[r] P) { if v.x == 7 { event("seven") } else { event("other") } }
}
effect Fwd<T: forget> { tail op fwd(v: T) -> Unit; }
handler Keep<T: forget>[u: Use<T>] for Fwd<T> {
    tail fwd(v: T) { u.use_it(v) }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = alloc_ref(a, P { x: 7 });
    with u = Deref(p) {
        with h = Keep<Ref[a] P>[u] { h.fwd(p); p.x }
    }
}
