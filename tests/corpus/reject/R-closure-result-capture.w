// corpus.md §5.K.6 R-closure-result-capture ❌ R-Escape

// A closure cannot return a borrow; `f()` would borrow `inner` (borrow-liveness monitor). A closure cannot return a borrow: M0 keeps no summary of what its result borrows. Decision 435: closures are summarised, so the escape is R-Escape where the closure runs.
//~ ERROR R-Escape @7
//~ UNCHECKED violation borrow-liveness
fn main() -> Int {
    let b = { let inner = 1; let f = || -> &Int { &inner }; f() };
    *b
}
//| let b = { let inner = 1; let f = || -> &Int { &inner }; f() };
