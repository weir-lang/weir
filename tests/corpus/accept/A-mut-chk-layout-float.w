// corpus.md §5.K.194 A-mut-chk-layout-float ✅ W-Align: a float's layout is its width in bytes, size and alignment both: `f32` is `(4, 4)`, `f64` `(8, 8)` (decision 3886)
// Kills `Index::layout_in`'s `ft.bits() / 8` replaced with `ft.bits() * 8` or `ft.bits() % 8`. Each `(size, align)` is coded as `4 · size + align`: `f32` 20, `f64` 40. Value 60.
//~ OUTCOME value 60
fn code(l: Layout) -> usize { l.size *% 4usize +% l.align }
fn main() -> usize {
    unsafe { code(layout_of<f32>()) +% code(layout_of<f64>()) }
}
