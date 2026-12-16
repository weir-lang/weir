// corpus.md §5.K.194 A-mut-interp-arena-chunk-reuse ✅ An arena takes a chunk from its backing only when its bump chunk cannot serve: a 128-aligned request raises a fresh chunk's alignment to 128 and a later one bumps in it; past 128 a request takes a dedicated chunk, first with no bump chunk, then just older than it, which keeps serving (decision 3886)
// The backing traces `chunk` per request. Arena `a`: one chunk for a 128-aligned block, twenty-one 8-byte ones and a second 128-aligned one, each padded by address in it. Arena `b`: a 256-aligned block's dedicated chunk, then an ordinary chunk for an 8-byte block, a second dedicated chunk, and the next 8-byte block bumped in the ordinary chunk. Every block is aligned (value 0). (kills `src/interp/storage.rs:572:13` (`chunk_align`'s `Lease` arm), `603:50` and `605:48` (`owner_alloc`'s padding by address and bump), `624:18` (`>` to `==`, `>=`) and `629:35` (`owner_refill`'s dedicated-chunk placement), as of 5b904ecd)
//~ OUTCOME value 0
//~ TRACE a, chunk, b, chunk, chunk, chunk
use std::alloc::{bump_alloc};
handler Rec(mut buf: &mut Slice u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) {
        event("chunk");
        unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) }
    }
    tail free(m: Mem[_]) { discard m }
    tail resize(m: &mut Mem[_], l: Layout) { () }
}
fn take[c: Alloc](a: usize) -> usize {
    let m = c.alloc(unsafe { layout_new(a, a) });
    let o = ptr_align_offset(unsafe { mem_ptr(&m) }, a);
    discard m;
    o
}
fn smalls[c: Alloc](n: Int) -> usize {
    if n == 0 { 0usize } else { take[c](8usize) +% smalls[c](n -% 1) }
}
fn main() -> usize {
    let buf = array_repeat(0u8, 65536);
    with h = Rec(array_view_mut(&mut buf), 0usize) {
        let a = arena[h]();
        let x = with a {
            event("a");
            take[a.alloc](128usize) +% smalls[a.alloc](20) +% take[a.alloc](128usize) +% smalls[a.alloc](1)
        };
        destroy a;
        let b = arena[h]();
        let y = with b {
            event("b");
            take[b.alloc](256usize) +% smalls[b.alloc](1) +% take[b.alloc](256usize) +% smalls[b.alloc](1)
        };
        destroy b;
        x +% y
    }
}
