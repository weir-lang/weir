// corpus.md §5.K.7 R-closure-mut-param-store ❌ R-Escape

// A store through a `&mut` parameter lands in the caller's storage (borrow-liveness monitor). The closure stores `&inner` through its `&mut` parameter, into the caller's storage. Decision 435: closures are summarised, so the escape is R-Escape where the closure runs.
//~ ERROR R-Escape @10
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
fn main() -> Int {
    let outer = 0;
    let s = S { r: &outer };
    { let inner = 1; let f = |d: &mut S| -> Unit { d.r = &inner }; f(&mut s) };
    *s.r
}
//| let f = |d: &mut S| -> Unit { d.r = &inner }; f(&mut s)
