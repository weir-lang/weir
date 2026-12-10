// corpus.md §5.K.115 A-pool-alloc-backing-calls ✅ R-Owner: every block through a pool's `alloc` (an explicit `alloc`, a box, `alloc_raw`, a `realloc_raw` that moves, another owner's chunk) is one call of the pool's backing with the block's own layout, in a slot of the pool's table, grown at its 17th slot; `resize` leaves the block, so `resize_raw` grows nothing and a shrinking `realloc_raw` keeps it; the release gives each block back, then the table (value 15, trace below)
// Decision 3874: a pool has no bump storage (core.md §1.3 `pool[c]()`, R-Owner clause 5, decision 884): natively a block through `p.alloc` is `weir_rt_pool_box`, a node no handle names. The interpreter bumped such blocks in arena chunks from the backing and grew one in place for `resize_raw` (trace `alloc, 4096, 64, grown, arena, alloc, other, 64, more, release, free, free`). The trace is the backing's calls: sizes and alignments, the 640-byte table (16 slots of 40 bytes) with the first block and the 1280-byte one with the 17th, the old table freed, then 17 blocks and the table at the release. (kills `owner_alloc`'s and `owner_resize`'s pool arms and `release_owner_storage`'s block arm)
//~ OUTCOME value 15
//~ TRACE alloc, 64, 64, alloc, 640, 8, alloc, 16, 8, alloc, 24, 8, kept, alloc, 32, 8, arena, alloc, 4096, 16, more, alloc, 16, 8, alloc, 16, 8, alloc, 16, 8, alloc, 16, 8, alloc, 16, 8, alloc, 16, 8, alloc, 16, 8, alloc, 16, 8, alloc, 16, 8, alloc, 16, 8, alloc, 16, 8, alloc, 16, 8, alloc, 1280, 8, free, release, free, free, free, free, free, free, free, free, free, free, free, free, free, free, free, free, free, free
struct P: forget { x: Int, y: Int }
fn say(n: usize) -> Unit { if n == 8usize { event("8") } else { if n == 16usize { event("16") } else { if n == 24usize { event("24") } else { if n == 32usize { event("32") } else { if n == 64usize { event("64") } else { if n == 640usize { event("640") } else { if n == 1280usize { event("1280") } else { if n == 4096usize { event("4096") } else { event("other") } } } } } } } } }
handler Trace[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { event("alloc"); say(l.size); say(l.align); up.alloc(l) }
    tail free(m: Mem[_]) { event("free"); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { event("resize"); up.resize(m, l) }
}
fn blocks[c: Alloc]() -> Int {
    let l = unsafe { layout_new(64usize, 64usize) };
    let m = c.alloc(l);
    c.free(m);
    let b = new[c] P { x: 3, y: 4 };
    let v = b.x;
    destroy b;
    let x = alloc_raw<Int>[c](3usize);
    unsafe { ptr_write(x, 5) };
    let n = if unsafe { resize_raw[c](x, 3usize, 4usize) } { event("grown"); 4usize } else { event("kept"); 3usize };
    let y = unsafe { realloc_raw[c](x, n, 1usize) };
    let z = unsafe { realloc_raw[c](y, 1usize, 4usize) };
    let s = unsafe { ptr_read(z) };
    unsafe { free_raw[c](z, 4usize) };
    v +% s
}
fn main[al: Alloc]() -> Int {
    with t = Trace[al] {
        let p = pool[t]();
        let v = with p {
            let v = blocks[p.alloc]();
            event("arena");
            let a = arena[p.alloc]();
            let k = with a { let r = alloc_ref(a, P { x: 7, y: 8 }); r.x };
            destroy a;
            event("more");
            for i in 0..12 { let b = new[p.alloc] P { x: i, y: i }; destroy b };
            v +% k
        };
        event("release");
        destroy p;
        v
    }
}
