// corpus.md §5.K.51 A-arena-resize-in-place ✅ R-Owner: an arena resizes its newest allocation in place when its chunk has room, declines an older one or one past the chunk's end, and bumps the next allocation after the new size (trace `grown, kept, kept, at1016`)
// `a`, 8 bytes at byte 16 of a 4096-byte chunk, grows to 1000; `b` is bumped at 1016; `a` is no longer the newest and stays; `b` cannot grow to 5000 in the 3080 bytes left; `b` is at byte 1016 of the chunk, whose base is 16-aligned, so 8 bytes short of a multiple of 16. (kills `owner_resize`'s newest-allocation test, its room `end - index` and the new bump `index + bump_size(n)`)
//~ OUTCOME value 1
//~ TRACE grown, kept, kept, at1016
fn main[al: Alloc]() -> Int {
    let s = arena[al]();
    with s {
        let a = alloc_raw<u8>[s.alloc](8usize);
        if unsafe { resize_raw[s.alloc](a, 8usize, 1000usize) } { event("grown") } else { event("kept") };
        let b = alloc_raw<u8>[s.alloc](8usize);
        if unsafe { resize_raw[s.alloc](a, 1000usize, 2000usize) } { event("grown") } else { event("kept") };
        if unsafe { resize_raw[s.alloc](b, 8usize, 5000usize) } { event("grown") } else { event("kept") };
        if unsafe { ptr_align_offset(b, 16usize) } == 8usize { event("at1016") } else { event("other") }
    };
    destroy s;
    1
}
