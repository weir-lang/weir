// corpus.md §5.K.207 R-region-tracked-moved-holds ❌ R-Escape: a tracked arena is moved, by `t = t` and as a block's value, past the end of a local that a value in it borrows
// A region whose owner is moved holds what it held, and takes that along where it leaves a scope (R-Escape, decision 16632).
//~ ERROR R-Escape @12
//~ ERROR R-Escape @18
//~ UNCHECKED violation borrow-liveness
struct W: destruct { b: &Int } drop { let v = *self.b; if v == 1 { event("w") } else { event("other") } }
fn moved[al: Alloc]() -> Unit {
    let u = {
        let a = 1;
        let t = tracked_arena[al]();
        alloc_ref(t, W { b: &a });
        t
    };
    destroy u
}
fn main[al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    { let a = 1; alloc_ref(t, W { b: &a }); t = t; () };
    destroy t;
    moved[al]();
    0
}
