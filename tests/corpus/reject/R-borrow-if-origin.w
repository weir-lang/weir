// corpus.md §5.K.5 R-borrow-if-origin ❌ R-Escape

// An `if` value carries both branches' origins.
//~ ERROR R-Escape @7
//~ UNCHECKED violation borrow-liveness
fn main() -> Int {
    let b = { let x = 1; if true { &x } else { &x } };
    *b
}
//| let b = { let x = 1; if true { &x } else { &x } }; *b
