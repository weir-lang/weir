// corpus.md §5.D.1 A-cap-param-effect-region-fixes-result ✅ R-Home
// `take<q: region>[s: Src<Ref[q] P>]() -> Ref[q] P` takes no value argument: the capability alone fixes `q`, and the result is a `Ref[a] P` (decision 265).
//~ OUTCOME value 7
struct P: forget { x: Int }
effect Src<T: forget> { tail op get() -> T; }
handler Deref<r: region>(p: Ref[r] P) for Src<Ref[r] P> {
    tail get() { self.p }
}
fn take<q: region>[s: Src<Ref[q] P>]() -> Ref[q] P { s.get() }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = alloc_ref(a, P { x: 7 });
    with s = Deref(p) {
        let r = take[s]();
        r.x
    }
}
