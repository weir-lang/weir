// corpus.md §5.W.18 R-dyn-escape-borrow ❌ R-Escape

// The box, marked `&` so it may hold a borrow (R-Dyn clause 3), captures a borrow of a local of `make` and is returned: its origins include `x` (R-Dyn clause 6), so the borrow escapes `x`'s block.
//~ UNCHECKED violation borrow-liveness
//~ ERROR R-Escape @9
fn make[al: Alloc]() -> Box[_] dyn & fn() -> Int {
    let x = 1;
    let r = &x;
    dyn[al] & || -> Int { *r }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let f = make[al]();
    let v = f();
    destroy f;
    v
}
