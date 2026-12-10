// corpus.md §5.K.7 R-closure-store-through-mut ❌ R-Escape

// `f` stores `&inner` through its capture `p: &mut S`, which `main` re-points before reading `s` (borrow-liveness monitor). Decision 435: closures are summarised, so the escape is R-Escape where the closure runs.
//~ ERROR R-Escape @12
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
fn main() -> Int {
    let outer = 0;
    let s = S { r: &outer };
    let t = S { r: &outer };
    let p = &mut s;
    { let inner = 1; let f = || -> Unit { p.r = &inner }; f(); p = &mut t; () };
    *s.r
}
//| { let inner = 1; let f = || -> Unit { p.r = &inner }; f(); p = &mut t; () };
