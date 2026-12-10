// corpus.md §5.L.13 R-loc-result-borrow-tail ❌ R-Escape

// A result that borrows a by-value parameter is reported at the tail that returns it. A function's result that borrows a by-value parameter is reported at the tail that returns it, not at the body's `{`.
//~ ERROR R-Escape @7
fn bad(x: Int) -> &Int {
    let y = x +% 1;
    &x
}
fn main() -> Int { let r = bad(1); *r }
