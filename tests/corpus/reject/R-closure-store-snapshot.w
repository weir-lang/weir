// corpus.md §5.K.7 R-closure-store-snapshot ❌ R-Escape

// `f` stores its capture `q` into its capture `s` while `q` points at `inner` (borrow-liveness monitor). Decision 435: closures are summarised, so the escape is R-Escape where the closure runs.
//~ ERROR R-Escape @11
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
fn main() -> Int {
    let outer = 0;
    let s = S { r: &outer };
    let q = &outer;
    let f = || -> Unit { s.r = q };
    { let inner = 1; q = &inner; f(); q = &outer; () };
    *s.r
}
//| let f = || -> Unit { s.r = q };
//| { let inner = 1; q = &inner; f(); q = &outer; () };
