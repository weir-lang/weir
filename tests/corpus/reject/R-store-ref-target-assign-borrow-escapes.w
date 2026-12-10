// corpus.md §5.J R-store-ref-target-assign-borrow-escapes ❌ R-Escape: A-store-ref-target-assign-borrow with the borrowed local ending before a copy of the `Ref` reads the target (decision 11850)
// The arena gains `x` at the store (R-Store clause 3) and outlives the block `x` ends with (R-Escape clause 10, reported at the store).
//~ ERROR R-Escape @11
//~ UNCHECKED violation borrow-liveness
struct S: forget copy { r: &Int }
fn main[al: Alloc]() -> Int {
    let k = 1;
    let t = arena[al]();
    let r = alloc_ref(t, S { r: &k });
    let r2 = r;
    { let x = 5; r.r = &x; 0 };
    let b = r2.r;
    let z = 9;
    destroy t;
    *b
}
