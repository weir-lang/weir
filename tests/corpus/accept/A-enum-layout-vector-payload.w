// corpus.md §5.W.2 A-enum-layout-vector-payload ✅ R-UnsafeScope: an enum is laid out as Rust lays a `repr(C, u8)` enum: the smallest tag that numbers its variants (none for one variant), its payload at its most aligned field's alignment past the tag, each variant's fields as a C struct, the enum aligned to that field and sized to a multiple of it, in the interpreter (`Index::layout`) and natively (decisions 3873, 12000)
// `layout_of` gives `(size, align)`: `W` (a `u8` then a `Simd[8] f32`, at payload offsets 0 and 32) is `(96, 32)`, `X` (a `Simd[64] u8`) `(128, 64)`, `Small` (one variant, so no tag: a `u8`, then a `u16` at 2) `(4, 2)`, and `Holds` (a `u8`, then a `W` at 32) `(128, 32)`. Each payload is read back through a plain borrow, which native code accesses at the field's full alignment. Value: each layout as `4 * size + align`, summed (1554), plus the lanes read (10).
//~ OUTCOME value 1564
enum W: forget copy { V(u8, Simd[8] f32), N(u8) }
enum X: forget copy { A(Simd[64] u8), B }
enum Small: forget copy { S(u8, u16) }
struct Holds: forget copy { t: u8, w: W }
fn code(l: Layout) -> usize { l.size *% 4usize +% l.align }
fn lanes(w: &W) -> usize {
    match &*w {
        V(t, v) => from<u8, usize>(*t) +% sat<f32, usize>(simd_lane(*v, 7usize)),
        N(t) => from<u8, usize>(*t),
    }
}
fn wide(x: &X) -> usize {
    match &*x {
        A(v) => from<u8, usize>(simd_lane(*v, 63usize)),
        B => 0usize,
    }
}
fn main() -> usize {
    let h = Holds { t: 1u8, w: V(2u8, simd_splat<Simd[8] f32>(3.0f32)) };
    let x = A(simd_splat<Simd[64] u8>(4u8));
    let sizes = unsafe { code(layout_of<W>()) +% code(layout_of<X>()) +% code(layout_of<Small>()) +% code(layout_of<Holds>()) };
    sizes +% lanes(&h.w) +% wide(&x) +% from<u8, usize>(h.t)
}
