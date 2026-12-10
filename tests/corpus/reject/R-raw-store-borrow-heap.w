// corpus.md §5.W.2 R-raw-store-borrow-heap ❌ R-Store

// A borrow stored through a raw pointer into `heap` outlives its referent: `heap` has no owner node in this unit, so the store is R-Store.
//~ ERROR R-Store @8
fn main[al: Alloc]() -> Int {
    let x = 5;
    let p: Ptr[_] &Int = alloc_raw<&Int>[al](1usize);
    unsafe { ptr_write(p, &x) };
    0
}
