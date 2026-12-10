// corpus.md §5.D.1 R-handler-effect-region-arg-escape ❌ R-Escape
// `handler H<a: region> for Get<Ref[a] P>` handles the effect at an argument naming its region parameter; the instance's capability now carries `Get<Ref[t] P>`, so `m.get()` is a `Ref[t] P` that cannot outlive `destroy t`. It had kept the binder's name, `Get<Ref[a] P>`, a region nothing at the `with` owns (decision 243; region-liveness monitor).
//~ ERROR R-Escape @12
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
effect Get<T: forget> { tail op get() -> T; }
handler H<a: region>(k: Ref[a] P) for Get<Ref[a] P> { tail get() { self.k } }
fn main[al: Alloc]() -> Int {
    let t = arena[al]();
    let r = with m = H(alloc_ref(t, P { x: 3 })) { m.get() };
    destroy t;
    r.x
}
