// corpus.md §5.K.15 A-tracked-closure-outer-region ✅ A closure stores `W[a]` into the captured `t`, where region `a` is a capture too and outlives `t`
// The closure ends no region `t` names (decision 314).
//~ OUTCOME value 1
//~ TRACE w
struct P: forget { x: Int }
struct W: destruct { b: Box[home] P } drop { event("w") }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let t = tracked_arena[al]();
    let f = || -> Unit {
        let w = with a { W { b: new[a.alloc] P { x: 1 } } };
        alloc_ref(t, w);
    };
    f();
    destroy t;
    destroy a;
    1
}
