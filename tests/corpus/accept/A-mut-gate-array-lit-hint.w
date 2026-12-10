// corpus.md §5.K.196 A-mut-gate-array-lit-hint ✅ W-Type: `[6, 7]` where an `Array[2] u8` is expected reads its unsuffixed elements as `u8`s: the expected array's element type is each element's hint
// (kills `src/check/expr.rs:1332:13: delete match arm Some(Ty::Array(_, t)) in Checker<'p>::check_array_lit`, as of b3dd1345, under which the elements stayed `Int`s and the `let` was W-Type) Value 7.
//~ OUTCOME value 7
fn main() -> Int {
    let a: Array[2] u8 = [6, 7];
    from<u8, Int>(array_get(&a, 1usize))
}
