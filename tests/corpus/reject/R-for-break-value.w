// corpus.md §5.K.47 R-for-break-value ❌ W-Type: a counted `for` is a `Unit` loop: a `break` with a value gives it another type
// (kills `src/check/expr.rs:1674:20: replace != with ==` and `src/check/expr.rs:1674:44: replace != with ==` in `Checker<'p>::check_for`) Static only.
//~ ERROR W-Type @5
fn main() -> Int {
    for i in 0..3 {
        break 5
    };
    1
}
