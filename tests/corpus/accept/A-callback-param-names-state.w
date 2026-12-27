// corpus.md §5.S.1 A-callback-param-names-state ✅ R-Spawn: R-callback-result-names-region's neighbour: the callback's parameter names the one region the handler's state is in, so the clause reads its state again after the run, and a closure that captures another node of that region may write it
// The clause sees all its state written by the run (R-Spawn clause 27, decision 16641).
struct K: forget copy { v: Int }
effect Each<T> { tail op each(f: fn(&T) -> Unit) -> Int; }
handler One<r: region>(y: Ref[r] K) for Each<Ref[r] K> { tail each(f: fn(&Ref[r] K) -> Unit) { let y = self.y; let n = y.v; f(&y); n +% y.v } }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, K { v: 3 });
    let z = alloc_ref(a, K { v: 4 });
    with t = One(y) { t.each(|q: &Ref[a] K| -> Unit { z.v = (**q).v; y.v = 9 }) } +% z.v
}
