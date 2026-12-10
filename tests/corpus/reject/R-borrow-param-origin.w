// corpus.md §5.K.5 R-borrow-param-origin ❌ R-Escape

// A result cannot borrow a by-value parameter. A result borrowing a by-value parameter dangles once the call returns.
//~ ERROR R-Escape @6
//~ UNCHECKED violation borrow-liveness
fn bad(x: Int) -> &Int { &x }
fn main() -> Int { let b = bad(1); *b }
//| fn bad(x: Int) -> &Int { &x }
