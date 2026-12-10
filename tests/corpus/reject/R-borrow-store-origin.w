// corpus.md §5.K.5 R-borrow-store-origin ❌ R-Escape

// Storing `&inner` through `b = &mut s` gives `s` the origin `inner`.
//~ ERROR R-Escape @11
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
fn main() -> Int {
    let outer = 0;
    let s = S { r: &outer };
    let b = &mut s;
    { let inner = 1; b.r = &inner; () };
    *s.r
}
//| let s = S { r: &outer }; let b = &mut s; { let inner = 1; b.r = &inner; () }; *s.r
