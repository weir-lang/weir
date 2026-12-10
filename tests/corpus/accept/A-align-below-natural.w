// corpus.md §5.W.23 A-align-below-natural ✅ W-Align: `align(N)` never lowers alignment: `align(1)` and `align(4)` on a struct of a `u64` leave it `(8, 8)`, as in Rust, and an `align(8)` enum stays `(16, 8)` (decision 3877)
// Each layout coded as `4 * size + align`: 40, 40 and 72, plus the values read back (5 + 6 + 7). Value 170.
//~ OUTCOME value 170
struct U: forget copy align(1) { x: u64 }
struct V: forget copy align(4) { x: u64 }
enum W: forget copy align(8) { P(u64), Q }
fn code(l: Layout) -> usize { l.size *% 4usize +% l.align }
fn main() -> usize {
    let u = U { x: 5u64 };
    let v = V { x: 6u64 };
    let w = P(7u64);
    let x = match &w { P(n) => wrap<u64, usize>(*n), Q => 0usize };
    let sizes = unsafe { code(layout_of<U>()) +% code(layout_of<V>()) +% code(layout_of<W>()) };
    sizes +% wrap<u64, usize>(u.x) +% wrap<u64, usize>(v.x) +% x
}
