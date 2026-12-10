// corpus.md §5.K.6 R-borrow-mut-arg-origin ❌ R-Escape

// `set` may store any argument's borrow through `&mut s`, so `s` gains `inner` (borrow-liveness monitor). `set` may store `&inner` through `&mut s`, so `s` gains the origin `inner`.
//~ ERROR R-Escape @11
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
fn set(dst: &mut S, src: &Int) -> Unit { dst.r = src; }
fn main() -> Int {
    let outer = 0;
    let s = S { r: &outer };
    { let inner = 1; set(&mut s, &inner); };
    *s.r
}
//| fn set(dst: &mut S, src: &Int) -> Unit { dst.r = src; }
//| { let inner = 1; set(&mut s, &inner); };
