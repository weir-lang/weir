// corpus.md §5.V R-glue-generic-effect-region-inner ❌ R-DropRow
//~ ERROR R-DropRow @18
// The glue of `H<Ref[a] P>` needs `Use<Ref[a] P>`; the innermost `Use` instance up to regions is `w`, at `b`. The run time cannot tell regions apart and would take `w`, so the checker takes it too and rejects the mismatch (core.md §8.14 A3/A4, decision 265).
struct P: forget { x: Int }
effect Use<T: forget> { tail op use_it(v: T) -> Unit; }
handler Deref<r: region>(anchor: Ref[r] P) for Use<Ref[r] P> {
    tail use_it(v: Ref[r] P) { if v.x == 7 { event("seven") } else { event("other") } }
}
struct H<T: forget>: destruct { v: T } drop[u: Use<T>] { u.use_it(self.v) }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = arena[al]();
    let p = alloc_ref(a, P { x: 7 });
    let o = alloc_ref(b, P { x: 5 });
    with u = Deref(p) {
        with w = Deref(o) {
            let h = H<Ref[a] P> { v: p };
            destroy h;
            p.x
        }
    }
}
//~ UNCHECKED violation region-identity
