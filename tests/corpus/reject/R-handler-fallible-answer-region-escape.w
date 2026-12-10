// corpus.md §5.D.1 R-handler-fallible-answer-region-escape ❌ R-Escape
// A `fallible` clause's `abort(v)` operand fixes the answer type `Ref[a] P`, which the `with` instantiates at `Ref[t] P`: `r` cannot outlive `destroy t`. The checker said W-Type before decision 391 (region-liveness monitor).
//~ ERROR R-Escape @11
struct P: forget { x: Int }
effect Get<T: forget> { fallible op get() -> T; }
handler H<a: region>(k: Ref[a] P) for Get<Ref[a] P> { fallible get() { abort(self.k) } }
fn main[al: Alloc]() -> Int {
    let t = arena[al]();
    let r = with m = H(alloc_ref(t, P { x: 3 })) { m.get() };
    destroy t;
    r.x
}
