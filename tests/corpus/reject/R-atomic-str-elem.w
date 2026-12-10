// corpus.md §5.K.33 R-atomic-str-elem ❌ W-Type: `atomic("s")` has no integer or `Bool` element
// (kills `src/check/builtins.rs:1432:9: replace Checker<'p>::check_atomic_elem_ty -> bool with true`) an atomic cell's element inferred from its operand is still checked.
//~ ERROR W-Type @6
//~ UNCHECKED ill-formed
fn main() -> Int {
    let a = atomic("s");
    0
}
