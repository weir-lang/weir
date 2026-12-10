// corpus.md §5.D.1 R-handler-once-answer-region-escape ❌ R-Escape
// A `once` clause's value fixes the answer type `Ref[a] P`, which the `with` instantiates at `Ref[t] P`: the body's `m.get()` is `Ref[t] P` and `r` cannot outlive `destroy t`. The checker said W-Type here (the body's `Ref[t] P` against the unsubstituted `Ref[a] P`) before decision 391 (region-liveness monitor).
//~ ERROR R-Escape @11
struct P: forget { x: Int }
effect Get<T: forget> { once op get() -> T; }
handler H<a: region>(k: Ref[a] P) for Get<Ref[a] P> { once get() cont c { cancel c; self.k } }
fn main[al: Alloc]() -> Int {
    let t = arena[al]();
    let r = with m = H(alloc_ref(t, P { x: 3 })) { m.get() };
    destroy t;
    r.x
}
