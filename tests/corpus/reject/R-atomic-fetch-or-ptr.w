// corpus.md §5.V R-atomic-fetch-or-ptr ❌ W-Type
// `fetch_and`, `fetch_or` and `fetch_xor` take an integer or `Bool` cell; a pointer cell has no bitwise update (its mark bits are `ptr_tag`'s; systems.md §4.2, decision 3883).
//~ ERROR W-Type @7
//~ UNCHECKED ill-formed
fn main[al: Alloc]() -> Int {
    let a = atomic(unsafe { alloc_raw<u8>[al](1usize) });
    let p = fetch_or(&a, unsafe { alloc_raw<u8>[al](1usize) }, SeqCst);
    0
}
