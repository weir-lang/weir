// corpus.md §5.K.194 A-mut-interp-rc-payload-layout ✅ An `Rc` cell is its 16-byte header padded to the payload's alignment and the payload, so its `alloc` asks the payload's size and alignment: 4 for an `f32`, 16 for a `Simd[4] i32` and for its `Mask` (decision 3886)
// The allocator traces each request's size then alignment: `rc` of `1.5f32` asks (20, 8), of a `Simd[4] i32` and of a `Mask` of it (32, 16). (kills `value_layout`'s `Simd`, `Mask` and `Float` arms in `src/interp/storage.rs`, `159:13`, `163:13`, `167:13`, and their sizes, `160:34`, `164:34` (`*` to `+`, `/`) and `168:36` (`/` to `*`, `%`), as of 5b904ecd)
//~ OUTCOME value 0
//~ TRACE 20, 8, 32, 16, 32, 16
use std::alloc::{bump_alloc};
handler Rec(mut buf: &mut Slice u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) {
        if l.size == 20usize { event("20") } else { if l.size == 32usize { event("32") } else { event("other") } };
        if l.align == 8usize { event("8") } else { if l.align == 16usize { event("16") } else { event("other") } };
        unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) }
    }
    tail free(m: Mem[_]) { discard m }
    tail resize(m: &mut Mem[_], l: Layout) { () }
}
fn main[fr: Free]() -> Int {
    let buf = array_repeat(0u8, 4096);
    with h = Rec(array_view_mut(&mut buf), 0usize) {
        let a = rc[h](1.5f32);
        let b = rc[h](simd_splat<Simd[4] i32>(3i32));
        let c = rc[h](simd_eq(simd_splat<Simd[4] i32>(3i32), simd_splat<Simd[4] i32>(3i32)));
        destroy[fr] a;
        destroy[fr] b;
        destroy[fr] c;
        0
    }
}
