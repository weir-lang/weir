// corpus.md §5.W.4 R-raw-store-local-unowned ❌ R-Store
// Raw storage of a region no owner in the unit holds outlives the call, so it may keep only what the arguments referred to: a borrow of the callee's local `x` is R-Store; run unchecked, `main` reads it after `keep` returned.
//~ ERROR R-Store @7
//~ UNCHECKED violation borrow-liveness
fn keep<r: region>(p: Ptr[r] &Int) -> Int {
    let x = 5;
    unsafe { ptr_write(p, &x) };
    x
}
fn main[a: Alloc]() -> Int {
    let p = alloc_raw<&Int>[a](1usize);
    let k = keep(p);
    let q = unsafe { ptr_read(p) };
    *q +% k
}
