// corpus.md §5.K.33 R-add-bool-operands ❌ W-Type: a trapping `add` on `Bool` operands is W-Type, not arithmetic
// (kills `src/check/builtins.rs:1196:66: replace && with || in Checker<'p>::check_fixed_pair`) only `Int` (where `int_ok`) or a fixed-width type is arithmetic; `int_ok` alone admits no other type.
//~ ERROR W-Type @6
//~ UNCHECKED ill-formed
fn main[p: Panic]() -> Int {
    let b = add[p](true, false);
    0
}
