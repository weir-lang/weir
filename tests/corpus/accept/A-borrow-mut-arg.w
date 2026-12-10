// corpus.md §5.K.6 A-borrow-mut-arg ✅ R-Escape

// The same call (as R-borrow-mut-arg-origin) with `&other`, which outlives `s`. `set` stores `&other` into `s`; `other` outlives `s`.
//~ OUTCOME value 2
struct S: forget { r: &Int }
fn set(dst: &mut S, src: &Int) -> Unit { dst.r = src; }
fn main() -> Int {
    let outer = 0;
    let other = 2;
    let s = S { r: &outer };
    set(&mut s, &other);
    *s.r
}
