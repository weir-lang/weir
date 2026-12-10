// corpus.md §5.D.1 A-handler-raise-answer-region-arg ✅ R-Home
// R-handler-raise-answer-region-escape's neighbour: the `raise` clause's answer type `Ref[a] P` is instantiated at `Ref[t] P`, and `r.x` is read before `destroy t` (value 3).
//~ OUTCOME value 3
struct P: forget { x: Int }
effect Get<T: forget> { raise op get() -> T; }
handler H<a: region>(k: Ref[a] P) for Get<Ref[a] P> { raise get() { self.k } }
fn main[al: Alloc]() -> Int {
    let t = arena[al]();
    let r = with m = H(alloc_ref(t, P { x: 3 })) { m.get() };
    let v = r.x;
    destroy t;
    v
}
