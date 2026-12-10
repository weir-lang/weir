// corpus.md §5.D.1 A-handler-effect-region-arg ✅ R-Home
// R-handler-effect-region-arg-escape's neighbour: a region-typed op result is written through the effect's type argument, which the handler instantiates with its region parameter, and the `Ref[t] P` is read before `destroy t` (value 3).
//~ OUTCOME value 3
struct P: forget { x: Int }
effect Get<T: forget> { tail op get() -> T; }
handler H<a: region>(k: Ref[a] P) for Get<Ref[a] P> { tail get() { self.k } }
fn main[al: Alloc]() -> Int {
    let t = arena[al]();
    let r = with m = H(alloc_ref(t, P { x: 3 })) { m.get() };
    let v = r.x;
    destroy t;
    v
}
