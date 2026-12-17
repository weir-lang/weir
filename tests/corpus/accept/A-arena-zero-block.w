// corpus.md §5.K.51 A-arena-zero-block ✅ R-Owner: an arena's `alloc` of no bytes takes no bump and no chunk but the root's address for it, `max(align, 16)`, in both runtimes; `resize` never grows it in place, and growing it by `realloc_raw` bumps afresh (trace `empty, kept, alloc, 4k, at24, at32, shrunk, kept, free`, value 4183)
// Decision 15263: natively an arena's `alloc` of no bytes answers rt.c's `ZERO_BLOCK` address with no bump, as the root's does (decision 14224), and the interpreter's `owner_alloc` makes it a block of no bytes at that address. The three empty blocks, at alignments 1, 64 and 4096, take no chunk (no `alloc` event before `empty`; before this a 4096-byte chunk and a dedicated one), at offsets 16, 64 and 4096 from twice their alignment, 4176. Resizing the first in place is declined. `x` is then the chunk's first bump, at byte 16 of a 16-aligned base; the empty `z` bumps nothing, so `y` is at byte 24 (8 past a multiple of 16; before this 32), and `z`'s growth to two slots bumps at byte 32 (0 past a multiple of 16), reading back 7: 4176 + 7 = 4183 in both runtimes, at -O0 and -O2. `h`, the newest, shrinks in place to no slots and is then refused growth, as any block of no bytes is. (kills `owner_alloc`'s zero-size test, `owner_resize`'s, and rt.c's)
//~ OUTCOME value 4183
//~ TRACE empty, kept, alloc, 4k, at24, at32, shrunk, kept, free
const LINE: usize = 64usize;
const PAGE: usize = 4096usize;
handler Trace[up: Alloc] for Alloc region up { tail alloc(l: Layout) { event("alloc"); if l.size == 4096usize { event("4k") } else { event("other") }; up.alloc(l) } tail free(p: Mem[_]) { event("free"); up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[al: Alloc]() -> usize {
    with t = Trace[al] {
        let s = arena[t]();
        let v = with s {
            let a = alloc_raw<u8>[s.alloc](0usize);
            let b = alloc_raw<u8>[s.alloc](0usize, LINE);
            let c = alloc_raw<u8>[s.alloc](0usize, PAGE);
            let offs = ptr_align_offset(a, 32usize) +% ptr_align_offset(b, 128usize) +% ptr_align_offset(c, 8192usize);
            event("empty");
            if unsafe { resize_raw[s.alloc](a, 0usize, 8usize) } { event("grown") } else { event("kept") };
            let x = alloc_raw<u64>[s.alloc](1usize);
            let z = alloc_raw<u64>[s.alloc](0usize);
            let y = alloc_raw<u64>[s.alloc](1usize);
            if ptr_align_offset(y, 16usize) == 8usize { event("at24") } else { event("other") };
            let g = unsafe { realloc_raw[s.alloc](z, 0usize, 2usize) };
            if ptr_align_offset(g, 16usize) == 0usize { event("at32") } else { event("other") };
            unsafe { ptr_write(g, 7u64) };
            let gv = unsafe { ptr_read(g) };
            let h = alloc_raw<u64>[s.alloc](1usize);
            if unsafe { resize_raw[s.alloc](h, 1usize, 0usize) } { event("shrunk") } else { event("other") };
            if unsafe { resize_raw[s.alloc](h, 0usize, 1usize) } { event("grown") } else { event("kept") };
            offs +% wrap<u64, usize>(gv)
        };
        destroy s;
        v
    }
}
