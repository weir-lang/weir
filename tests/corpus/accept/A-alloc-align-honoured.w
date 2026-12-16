// corpus.md §5.W.2 A-alloc-align-honoured ✅ R-UnsafeScope: every built-in allocator returns a block aligned to its layout's alignment: `ptr_align_offset` at 32, 64 and 4096 is 0 for the root heap, an arena (also after a 3-byte allocation), a tracked arena, a pool, and an arena over an arena, over a pool and over a `bump_alloc` handler
// Decision 3870: the root's `alloc` is `malloc` up to 16 and `posix_memalign` past it; an arena pads its bump by address against its chunk alignment, raised to a request's up to 64 (a refill), past 64 a dedicated chunk. The interpreter's bases are as aligned as native code guarantees and no more (decision 3871), so each 0 is a property of the allocator, not of where a block happened to land. Value 0 in both runtimes, at -O0 and -O2.
//~ OUTCOME value 0
use std::alloc::{bump_alloc};
fn off[c: Alloc](a: usize) -> usize {
    let l = unsafe { layout_new(a, a) };
    let m = c.alloc(l);
    let p = unsafe { mem_ptr(&m) };
    let o = ptr_align_offset(p, a);
    c.free(m);
    o
}
fn offs[c: Alloc]() -> usize {
    off[c](32usize) +% off[c](64usize) +% off[c](4096usize)
}
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } }
    tail free(p: Mem[_]) { discard p }
    tail resize(p: &mut Mem[_], l: Layout) { () }
}
fn main[al: Alloc]() -> usize {
    let root = offs[al]();
    let a = arena[al]();
    let ar = with a { offs[a.alloc]() };
    let a3 = with a {
        let x = alloc_raw<u8>[a.alloc](3usize);
        offs[a.alloc]()
    };
    let t = tracked_arena[al]();
    let tr = with t { offs[t.alloc]() };
    destroy t;
    let p = pool[al]();
    let pr = with p { offs[p.alloc]() };
    let aa = with a {
        let b = arena[a.alloc]();
        with b { offs[b.alloc]() }
    };
    let ap = with p {
        let c = arena[p.alloc]();
        with c { offs[c.alloc]() }
    };
    destroy p;
    let buf = array_repeat(0u8, 65536);
    let ab = with h = Bump(array_view_mut(&mut buf), 0usize) {
        let d = arena[h]();
        with d { offs[d.alloc]() }
    };
    root +% ar +% a3 +% tr +% pr +% aa +% ap +% ab
}
