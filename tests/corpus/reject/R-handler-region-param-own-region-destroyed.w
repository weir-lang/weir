// corpus.md §5.D.1 R-handler-region-param-own-region-destroyed ❌ R-Escape: R-handler-region-param-effect-arg with the `Ref` put into `a0` itself: `Slot`'s `r` is `a0` for every value it holds, and `a0` is destroyed inside the `with` before `h.get()`
// Decision 12871 (review of decision 12709). The handled `Put<Ref[a0] P>` names the region its values lie in, so `region-identity` stays silent; `h` depends on `a0` (R-Escape at `h.get()`), and unchecked the clause reads a `P` whose region was released (region-liveness monitor).
//~ ERROR R-Escape @17
//~ UNCHECKED violation region-liveness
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
        destroy a0;
        h.get()
    }
}
