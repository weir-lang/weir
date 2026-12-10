// corpus.md §5.D.1 A-handler-region-param-effect-arg ✅ W-Type
// `Slot<r: region>` handles `Put<Ref[r] P>`: its instance at `r` = `a0` takes `Ref[a0] P` values, and its clauses store them in `self.o: Option<Ref[a0] P>`. Before decision 242 the handled effect kept the written `r` and both the call and the clauses were rejected.
//~ OUTCOME value 7
struct P: forget { x: Int }
effect Put<T: forget> { tail op put(v: T) -> Unit; tail op get() -> Int; }
handler Slot<r: region>(mut o: Option<Ref[r] P>) for Put<Ref[r] P> {
    tail put(v: Ref[r] P) { self.o = Some<Ref[r] P>(v) }
    tail get() { match self.o { Some(q) => q.x, None => 0 } }
}
fn main[al: Alloc]() -> Int {
    let a0 = arena[al]();
    let base = alloc_ref(a0, P { x: 1 });
    with h = Slot(Some<Ref[a0] P>(base)) {
        h.put(alloc_ref(a0, P { x: 7 }));
        h.get()
    }
}
