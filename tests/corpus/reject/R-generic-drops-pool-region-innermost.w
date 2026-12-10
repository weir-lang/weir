// corpus.md §5.K.159 R-generic-drops-pool-region-innermost ❌ R-DropRow: R-generic-drops-pool-region-first with `[u, w]` and a lexical `destroy v`: the innermost `Use` in the callee, `y`, is `w` at `b`, which the glue gets though the pool's first is `u`
// (decision 1621) The call took `u`, the pool's first, as the glue's capability and accepted; the run hands it `y`, and `region-identity` reports its `use_it` handed a `Ref` into `a` at `w`'s `Use<Ref[b] P>` (decision 12709; before it the run traced `other`).
//~ ERROR R-DropRow @19
//~ UNCHECKED violation region-identity
struct P: forget { x: Int }
effect Use<T: forget> { tail op use_it(v: T) -> Unit; }
handler Deref<r: region>(anchor: Ref[r] P) for Use<Ref[r] P> {
    tail use_it(v: Ref[r] P) { if v.x == self.anchor.x { event("same") } else { event("other") } }
}
struct H<T: forget>: destruct { v: T } drop[u: Use<T>] { u.use_it(self.v) }
fn f<T: drops {x, y}, q: region, s: region>[x: Use<Ref[q] P>, y: Use<Ref[s] P>](v: T) -> Unit { destroy v }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = arena[al]();
    let p = alloc_ref(a, P { x: 7 });
    let o = alloc_ref(b, P { x: 5 });
    with u = Deref(p) {
        with w = Deref(o) {
            f<H<Ref[a] P>>[u, w](H<Ref[a] P> { v: p });
            p.x
        }
    }
}
