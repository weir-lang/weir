// corpus.md §5.K.196 A-mut-gate-array-lit-never ✅ W-Type: an array literal whose first element diverges takes its element type from the next one: a `!` element fixes nothing
// (kills `src/check/expr.rs:1353:25: replace match guard info.ty != Ty::Never with true in Checker<'p>::check_array_lit`, as of b3dd1345, under which the element type was `!` and the `1` was W-Type) Value 4.
//~ OUTCOME value 4
fn f(c: Bool) -> Int {
    let a = [if c { return 4 } else { return 5 }, 1];
    array_get(&a, 1usize)
}
fn main() -> Int { f(true) }
