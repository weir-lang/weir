// corpus.md §5.D.1 R-name-region-alloc-raw-targ ❌ W-Name: a built-in's written type argument names its regions where it is written, like every written type
// `alloc_raw<Ref[zz] Int>` names a region nothing binds. Every written type is resolved by one resolver, which reports a region nothing binds there (core.md W-Name clause 2, R-Home clause 12); Before decision 695 `alloc_raw`'s type argument was resolved without the W-Name check and accepted.
//~ ERROR W-Name @5
fn main[al: Alloc]() -> Int {
    let p = alloc_raw<Ref[zz] Int>[al](1usize);
    unsafe { free_raw[al](p, 1usize) };
    1
}
