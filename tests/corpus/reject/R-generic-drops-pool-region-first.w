// corpus.md §5.K.159 R-generic-drops-pool-region-first ❌ R-DropRow: a `drops` bound with two `Use` capabilities equal up to regions: the callee's `destroy[x, y] v` hands `H`'s glue the first, `w` at `b`, for its `Use<Ref[a] P>`
// (found by decision 1620's survivor `replace match guard c.glue_serves(g, p).is_none() with false` in `Checker::destroyable_by`; decision 1621) The call checked the glue against the pool's first instance up to regions, `w`, found it a mismatch and dropped it as an effect the atoms report, which `u` supplies. The glue gets `w`, and `region-identity` reports its `use_it` handed a `Ref` into `a` at `w`'s `Use<Ref[b] P>` (decision 12709; before it the run could not tell the regions apart, decision 265, and traced `other`). Any capability of the bound that is the glue's instance up to regions may be the one the callee takes, so each must be it exactly.
//~ ERROR R-DropRow @19
//~ UNCHECKED violation region-identity
struct P: forget { x: Int }
effect Use<T: forget> { tail op use_it(v: T) -> Unit; }
handler Deref<r: region>(anchor: Ref[r] P) for Use<Ref[r] P> {
    tail use_it(v: Ref[r] P) { if v.x == self.anchor.x { event("same") } else { event("other") } }
}
struct H<T: forget>: destruct { v: T } drop[u: Use<T>] { u.use_it(self.v) }
fn f<T: drops {x, y}, q: region, s: region>[x: Use<Ref[q] P>, y: Use<Ref[s] P>](v: T) -> Unit { destroy[x, y] v }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = arena[al]();
    let p = alloc_ref(a, P { x: 7 });
    let o = alloc_ref(b, P { x: 5 });
    with u = Deref(p) {
        with w = Deref(o) {
            f<H<Ref[a] P>>[w, u](H<Ref[a] P> { v: p });
            p.x
        }
    }
}
