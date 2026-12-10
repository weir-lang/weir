// corpus.md §5.D.1 R-cap-param-effect-region-result-escapes ❌ R-Escape
//~ ERROR R-Escape @15
// `take<q>[s: Src<Ref[q] P>]() -> Ref[q] P`: the capability fixes `q` to the block's arena `a`, so the result cannot leave the block (decision 265).
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
effect Src<T: forget> { tail op get() -> T; }
handler Deref<r: region>(p: Ref[r] P) for Src<Ref[r] P> {
    tail get() { self.p }
}
fn take<q: region>[s: Src<Ref[q] P>]() -> Ref[q] P { s.get() }
fn main[al: Alloc]() -> Int {
    let r = {
        let a = arena[al]();
        let p = alloc_ref(a, P { x: 7 });
        with s = Deref(p) { take[s]() }
    };
    r.x
}
