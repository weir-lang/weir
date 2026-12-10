// corpus.md §5.K.6 R-closure-result-param ❌ R-Escape

// A closure's result cannot borrow its own by-value parameter (borrow-liveness monitor). The closure returns a borrow of its own by-value parameter, which ends with the call. Decision 435: closures are summarised, so the escape is R-Escape where the closure runs.
//~ ERROR R-Escape @7
//~ UNCHECKED violation borrow-liveness
fn main() -> Int {
    let f = |x: Int| -> &Int { &x };
    let b = f(1);
    *b
}
//| let f = |x: Int| -> &Int { &x };
