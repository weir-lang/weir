// corpus.md §5.D.1 R-handler-raise-answer-region-escape ❌ R-Escape
// `handler H<a: region> for Get<Ref[a] P>` fixes its answer type by a `raise` clause's value, `self.k: Ref[a] P`; the `with` instantiates `a` at `t`, so the answer is `Ref[t] P` and `r` cannot outlive `destroy t`. The answer type had kept the binder's name `a`, so `r` named no region the `with` owns (decision 391; the `tail` variant is R-handler-effect-region-arg-escape; region-liveness monitor).
//~ ERROR R-Escape @12
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
effect Get<T: forget> { raise op get() -> T; }
handler H<a: region>(k: Ref[a] P) for Get<Ref[a] P> { raise get() { self.k } }
fn main[al: Alloc]() -> Int {
    let t = arena[al]();
    let r = with m = H(alloc_ref(t, P { x: 3 })) { m.get() };
    destroy t;
    r.x
}
