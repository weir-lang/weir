// corpus.md §5.D.1 A-rpoly-closure-owner-shadows-binder ✅ W-Type
// Inside a `for<r: region>` closure, an owner `r` declared in its body is the innermost binder of `r`: `Ref[r] P` names that owner's region, not the closure's.
//~ OUTCOME value 5
struct P: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let r = arena[al]();
    let o = alloc_ref(r, P { x: 2 });
    let c = for<r: region>[a: Alloc[r]] |n: Int| -> Int {
        let r = arena[al]();
        let y: Ref[r] P = alloc_ref(r, P { x: n });
        let v = y.x;
        destroy r;
        v
    };
    let t = arena[al]();
    let v = with t { c[t.alloc](3) };
    destroy t;
    v +% o.x
}
