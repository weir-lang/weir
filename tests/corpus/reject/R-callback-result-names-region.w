// corpus.md §5.S.1 R-callback-result-names-region ❌ R-Spawn: a clause keeps a fact or a frozen borrow of its state over the run of a callback whose closure writes that state, where the callback's type names the region only in its result, and where it names a second region of the handler that is the first one at the `with`
//~ ERROR R-Spawn @19
//~ ERROR R-Spawn @22
// The clause's own call of the callback is said to write what its parameters name, in the handler's regions (R-Spawn clause 27, decision 16641): nothing in the first, `q` and not `r` in the second. A-callback-param-names-state has a handler that sees it.
//~ UNCHECKED violation fact
struct K: forget copy { v: Int }
effect Next<T> { tail op next(f: fn() -> T) -> Int; }
effect Each<T> { tail op each(f: fn(&T) -> Unit) -> Int; }
fn need(x: Int) -> Int requires x < 10 { x }
fn frozen(f: fn() -> Unit, m: &K) -> Int { let n = m.v; f(); n +% m.v }
fn run(f: fn() -> Unit) -> Unit { f() }
handler Src<r: region>(y: Ref[r] K) for Next<Ref[r] K> { tail next(f: fn() -> Ref[r] K) { let y = self.y; let p = &*y; if p.v < 10 { run(|| -> Unit { let q = f(); () }); need(p.v) } else { 0 } } }
handler Two<r: region, q: region>(y: Ref[r] K, z: Ref[q] K) for Each<Ref[q] K> { tail each(f: fn(&Ref[q] K) -> Unit) { let y = self.y; let z = self.z; frozen(|| -> Unit { f(&z) }, &*y) } }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, K { v: 3 });
    let z = alloc_ref(a, K { v: 4 });
    let n = with s = Src(y) {
        s.next(|| -> Ref[a] K { y.v = 99; z }) };
    y.v = 3;
    n +% with t = Two(y, z) {
        t.each(|q: &Ref[a] K| -> Unit { y.v = 99 }) }
}
