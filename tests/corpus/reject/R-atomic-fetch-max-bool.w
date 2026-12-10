// corpus.md §5.V R-atomic-fetch-max-bool ❌ W-Type
// `fetch_max` and `fetch_min` take an integer cell: a `Bool` or pointer cell has no order to take the maximum in (systems.md §4.2, decision 3897).
//~ ERROR W-Type @8
//~ ERROR W-Type @10
//~ UNCHECKED ill-formed
fn main[al: Alloc]() -> Int {
    let f = atomic(true);
    let m = fetch_max(&f, false, SeqCst);
    let p = atomic(unsafe { alloc_raw<u8>[al](1usize) });
    let q = fetch_min(&p, unsafe { alloc_raw<u8>[al](1usize) }, SeqCst);
    0
}
