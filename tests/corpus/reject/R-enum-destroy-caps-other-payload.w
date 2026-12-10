// corpus.md §5.T R-enum-destroy-caps-other-payload ❌ R-DropRow `destroy[u] e` of an enum is the pool every variant's payload glue draws from: `K`'s `Log` is not in it, nor in scope
//~ ERROR R-DropRow @20
struct P: forget { x: Int }
effect Use<T: forget> { tail op use_it(v: T) -> Unit; }
effect Log { tail op log(n: Int) -> Unit; }
handler Deref<r: region>(anchor: Ref[r] P) for Use<Ref[r] P> {
    tail use_it(v: Ref[r] P) { if v.x == 7 { event("seven") } else { event("other") } }
}
struct H<T: forget>: destruct { v: T } drop[u: Use<T>] { u.use_it(self.v) }
struct K: destruct { n: Int } drop[l: Log] { l.log(self.n) }
enum E<T: forget>: destruct { Has(H<T>), Other(K) }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = arena[al]();
    let p = alloc_ref(a, P { x: 7 });
    let o = alloc_ref(b, P { x: 5 });
    with u = Deref(p) {
        with w = Deref(o) {
            let e = Has<Ref[a] P>(H<Ref[a] P> { v: p });
            destroy[u] e;
            p.x
        }
    }
}
