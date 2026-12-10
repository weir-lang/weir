// corpus.md §5.T A-enum-destroy-caps-not-lexical ✅ `destroy[u] e` of an enum is the pool its payload's destructor draws from, not the lexical scope (the innermost `Use` is at another region)
//~ OUTCOME value 7
//~ TRACE seven
struct P: forget { x: Int }
effect Use<T: forget> { tail op use_it(v: T) -> Unit; }
handler Deref<r: region>(anchor: Ref[r] P) for Use<Ref[r] P> {
    tail use_it(v: Ref[r] P) { if v.x == 7 { event("seven") } else { event("other") } }
}
struct H<T: forget>: destruct { v: T } drop[u: Use<T>] { u.use_it(self.v) }
enum E<T: forget>: destruct { Has(H<T>), Nope }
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
