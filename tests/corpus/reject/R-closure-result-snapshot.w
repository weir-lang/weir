// corpus.md §5.K.7 R-closure-result-snapshot ❌ R-Escape

// `f` returns its capture `r`, which points at `inner` only while `f` runs (borrow-liveness monitor). `f` returns captured `r`, which points at `inner` when `f` runs; `r` is restored before `b` is read. Decision 435: closures are summarised, so the escape is R-Escape where the closure runs.
//~ ERROR R-Escape @10
//~ UNCHECKED violation borrow-liveness
fn main() -> Int {
    let outer = 0;
    let r = &outer;
    let f = || -> &Int { r };
    let b = { let inner = 1; r = &inner; let y = f(); r = &outer; y };
    *b
}
//| let f = || -> &Int { r };
//| let b = { let inner = 1; r = &inner; let y = f(); r = &outer; y };
