// corpus.md §5.K.6 R-closure-capture-store ❌ R-Escape

// `f` stores `&inner` into its capture `s` (borrow-liveness monitor). `f` stores a borrow into its capture `s`; M0 keeps no closure summary to replay at the call. Decision 435: closures are summarised, so the escape is R-Escape where the closure runs.
//~ ERROR R-Escape @10
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
fn main() -> Int {
    let outer = 0;
    let s = S { r: &outer };
    { let inner = 1; let f = || -> Unit { s.r = &inner }; f() };
    *s.r
}
//| { let inner = 1; let f = || -> Unit { s.r = &inner }; f() };
