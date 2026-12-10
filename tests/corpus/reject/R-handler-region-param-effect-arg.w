// corpus.md §5.D.1 R-handler-region-param-effect-arg ❌ W-Type
// `Slot<r: region>` handles `Put<Ref[r] P>`; instantiated with `r` = `a0`, `h.put` takes a `Ref[a0] P`, and a `Ref[a] P` into the block's arena `a` mismatches. Before decision 242 the handled effect kept the written `Put<Ref[r] P>`, so the call was rejected against `Ref[r] P` and the clauses against `Ref[a0] P` for the wrong reason.
//~ ERROR W-Type @17
//~ UNCHECKED violation region-identity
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
        let v = {
            let a = arena[al]();
            h.put(alloc_ref(a, P { x: 7 }));
            0
        };
        h.get() +% v
    }
}
// Decision 12709: unchecked, region-identity reports the type naming a region its storage is not in before the run reaches what the header describes.
