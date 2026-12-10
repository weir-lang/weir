// corpus.md §5.K.6 A-borrow-store-through-mut ✅ R-Escape

// A store through `&mut s` is a store into a local, not into storage outside locals. A store through `&mut s` gives `s` the stored origin; `other` outlives every use.
//~ OUTCOME value 1
struct S: forget { r: &Int }
fn main() -> Int {
    let outer = 0;
    let other = 1;
    let s = S { r: &outer };
    let b = &mut s;
    b.r = &other;
    *s.r
}
//| let s = S { r: &outer }; let b = &mut s; b.r = &other; *s.r
