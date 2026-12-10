// corpus.md §5.K.34 R-assign-field-of-call ❌ W-Type: `mk().a = 2` assigns to a field of a call's value, which is no place
// The left side of `=` is a place: a variable, a field of a place or a dereference (W-Type). Unchecked, the interpreter finds no place. (kills `src/check/expr.rs:1618:20: replace match guard place.is_place() with true in Checker<'p>::check_assign`)
//~ ERROR W-Type @8
//~ UNCHECKED ill-formed
struct P: forget copy { a: Int }
fn mk() -> P { P { a: 1 } }
fn main() -> Int {
    mk().a = 2;
    0
}
