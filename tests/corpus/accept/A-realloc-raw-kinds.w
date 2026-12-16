// corpus.md §5.W.2 A-realloc-raw-kinds ✅ R-UnsafeScope: `realloc_raw` grows an allocation through the root, an arena (its newest block in place, an older one moved), a pool, a handler that forwards to the root and one that grows its newest block in place, and shrinks one through the root; the slots it keeps hold their values (value 126, trace `alloc, resize, alloc, free, free, bump, grow, kept, free`)
// The forwarding handler sees `resize`, then `alloc`, then `free` of the old block, the ops `buf_push`'s copy branch performed before (decision 1420); the growing one sees only `grow`. Natively the root `realloc`s and the arena runs `weir_rt_arena_resize`, else bumps and copies.
//~ OUTCOME value 126
//~ TRACE alloc, resize, alloc, free, free, bump, grow, kept, free
handler Trace[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { event("alloc"); up.alloc(l) }
    tail free(m: Mem[_]) { event("free"); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { event("resize"); up.resize(m, l) }
}
handler Bump(mut buf: &mut Slice u8, mut last: usize, mut top: usize) for Alloc {
    tail alloc(l: Layout) {
        event("bump");
        self.last = self.top;
        self.top = self.top +% l.size;
        unsafe { mem_from_ptr(ptr_offset(bytes_storage(&mut *self.buf), self.last), l.size) }
    }
    tail free(m: Mem[_]) { event("free"); discard m }
    tail resize(m: &mut Mem[_], l: Layout) {
        event("grow");
        unsafe {
            let at = mem_from_ptr(ptr_offset(bytes_storage(&mut *self.buf), self.last), l.size);
            let old = mem_into_ptr(replace(m, at));
        };
        self.top = self.last +% l.size;
    }
}
fn grown[a: Alloc](m: usize) -> Int {
    let p = alloc_raw<Int>[a](2usize);
    unsafe { ptr_write(p, 10); ptr_write(ptr_offset(p, 1usize), 20); };
    let q = unsafe { realloc_raw[a](p, 2usize, m) };
    let s = unsafe { ptr_read(q) +% ptr_read(ptr_offset(q, 1usize)) };
    unsafe { free_raw[a](q, m) };
    s
}
fn main[al: Alloc]() -> Int {
    let r = grown[al](8usize);
    let s = arena[al]();
    let n = with s {
        let a = grown[s.alloc](8usize);
        let p = alloc_raw<Int>[s.alloc](2usize);
        unsafe { ptr_write(p, 1); ptr_write(ptr_offset(p, 1usize), 2); };
        let later = alloc_raw<u8>[s.alloc](1usize);
        let q = unsafe { realloc_raw[s.alloc](p, 2usize, 600usize) };
        a +% unsafe { ptr_read(q) +% ptr_read(ptr_offset(q, 1usize)) }
    };
    destroy s;
    let p = pool[al]();
    let m = with p { grown[p.alloc](8usize) };
    destroy p;
    let t = with tr = Trace[al] { grown[tr](8usize) };
    let b = array_repeat(0u8, 64);
    with o = Bump(array_view_mut(&mut b), 0usize, 0usize) {
        let p = alloc_raw<u8>[o](2usize);
        unsafe { ptr_write(p, 3u8); ptr_write(ptr_offset(p, 1usize), 4u8); };
        let q = unsafe { realloc_raw[o](p, 2usize, 9usize) };
        if unsafe { ptr_read(ptr_offset(q, 1usize)) } == 4u8 { event("kept") } else { event("lost") };
        unsafe { free_raw[o](q, 9usize) }
    };
    let w = alloc_raw<Int>[al](4usize);
    unsafe { ptr_write(w, 1); ptr_write(ptr_offset(w, 1usize), 2); ptr_write(ptr_offset(w, 2usize), 3); ptr_write(ptr_offset(w, 3usize), 4); };
    let x = unsafe { realloc_raw[al](w, 4usize, 2usize) };
    let h = unsafe { ptr_read(x) +% ptr_read(ptr_offset(x, 1usize)) };
    unsafe { free_raw[al](x, 2usize) };
    r +% n +% m +% t +% h
}
