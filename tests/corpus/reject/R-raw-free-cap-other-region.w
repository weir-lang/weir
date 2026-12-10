// corpus.md §5.K.33 R-raw-free-cap-other-region ❌ W-Cap: `free_raw[fr](p, 1usize)` of an arena slot with the heap `Free`
// (kills `src/check/raw.rs:270:9: replace Checker<'p>::region_cap_eff -> Eff with Default::default()`) `free_raw` takes the `Free` serving the pointer's region, here the arena `s`'s; run unchecked, no `Free` for `s` is supplied (ambient monitor).
//~ ERROR W-Cap @9
//~ UNCHECKED violation ambient
fn main[al: Alloc, fr: Free]() -> Int {
    let s = arena[al]();
    with s {
        let p = alloc_raw<Int>[s.alloc](1usize);
        unsafe { ptr_write(p, 4); let v = ptr_read(p); free_raw[fr](p, 1usize); v }
    }
}
