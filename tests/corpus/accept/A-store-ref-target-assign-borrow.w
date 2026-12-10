// corpus.md §5.J A-store-ref-target-assign-borrow ✅ R-Store: a borrow stored by assignment into a field of an arena's `Ref` target, read back while the borrowed local lives (decision 11850; value 5)
// A `Ref` target is region storage too: the arena, which this code binds, gains what the value borrows (R-Store clause 3). R-Store at 8c66da760, which refused every borrow-carrying store into a `Ref` target.
//~ OUTCOME value 5
struct S: forget copy { r: &Int }
fn main[al: Alloc]() -> Int {
    let k = 1;
    let x = 5;
    let t = arena[al]();
    let r = alloc_ref(t, S { r: &k });
    r.r = &x;
    let b = r.r;
    destroy t;
    *b
}
