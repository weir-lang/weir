// corpus.md §5.K.5 A-borrow-pick ✅ R-Escape

// A call result's origins are its borrow arguments', which outlive the use.
//~ OUTCOME value 1
fn pick(a: &Int, b: &Int) -> &Int { a }
fn main() -> Int { let x = 1; let y = 2; let r = pick(&x, &y); *r }
//| let x = 1; let y = 2; let r = pick(&x, &y); *r
