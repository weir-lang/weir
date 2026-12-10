// corpus.md §5.K.7 R-borrow-store-region-ref ❌ R-Escape

// A borrow stored into a region-owned value escapes local confinement (borrow-liveness monitor). The arena, whose `Ref` target the store lands in, gains the borrow and outlives the block `inner` ends with (R-Store clause 3; R-Store until decision 11850).
//~ ERROR R-Escape @11
//~ UNCHECKED violation borrow-liveness
struct B: forget { r: &Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let s = 0;
    let p = alloc_ref(a, B { r: &s });
    let x = { let inner = 1; p.r = &inner; 0 };
    *p.r +% x
}
//| let p = alloc_ref(a, B { r: &s }); let x = { let inner = 1; p.r = &inner; 0 };
