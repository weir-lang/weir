// corpus.md §5.V A-glue-generic-effect-region ✅ R-DropRow
// The glue of `H<Ref[a] P>` takes `Use<Ref[a] P>`, which `Deref` at `a` handles. The interpreter's `cap_by_effect` compared keys spelled where they were written (`Use<Ref[r] P>` in the handler), so the checked program hit an ambient violation; instances now match up to regions at run time, and the checker requires the regions too (decision 265).
//~ OUTCOME value 7
//~ TRACE seven
struct P: forget { x: Int }
effect Use<T: forget> { tail op use_it(v: T) -> Unit; }
handler Deref<r: region>(anchor: Ref[r] P) for Use<Ref[r] P> {
    tail use_it(v: Ref[r] P) { if v.x == 7 { event("seven") } else { event("other") } }
}
struct H<T: forget>: destruct { v: T } drop[u: Use<T>] { u.use_it(self.v) }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = alloc_ref(a, P { x: 7 });
    with u = Deref(p) {
        let h = H<Ref[a] P> { v: p };
        destroy h;
        p.x
    }
}
