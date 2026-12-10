// corpus.md §5.L.4 R-ref-store-copied-handle ❌ R-Escape: a block-local borrow stored through a copy of a `Ref` handle is read through the original
// `r2` is a copy of `r`: both reach one region value, whose binder `p` gains the borrow stored through `r2` and outlives the block `y` ends with (decision 658; R-Store clause 3; R-Store until decision 11850).
//~ ERROR R-Escape @8
//~ UNCHECKED violation borrow-liveness
struct S: forget copy { b: &Int }
fn main[al: Alloc]() -> Int {
    let a = 1; let p = arena[al](); let r = alloc_ref(p, S { b: &a });
    { let y = 2; let r2 = r; let rr = &r2; rr.b = &y };
    let v = *r.b;
    destroy p;
    v
}
