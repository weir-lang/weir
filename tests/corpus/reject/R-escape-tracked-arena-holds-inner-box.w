// corpus.md §5.K.207 R-escape-tracked-arena-holds-inner-box ❌ R-Escape: a value that owns a box of the inner arena `a` is put in the tracked arena `t`, which outlives `a` and destroys the value as it ends
// What `alloc_ref` puts in `t` is part of `t`'s type from there on.
//~ ERROR R-Escape @10
//~ ERROR R-Escape @11
//~ UNCHECKED violation region-liveness
struct N: forget { x: Int }
struct W: destruct { b: Box[home] N }
fn main[al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    { let a = arena[al](); let w = with a { W { b: new[a.alloc] N { x: 1 } } }; alloc_ref(t, w); };
    destroy t;
    0
}
