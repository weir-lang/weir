// corpus.md §5.K.196 A-mut-gate-array-repeat-hint ✅ W-Type: `array_repeat(7, 2usize)` where an `Array[2] u8` is expected reads its unsuffixed value as a `u8`: the expected array's element type is the value's hint
// (kills `src/check/array.rs:37:13: delete match arm Some(Ty::Array(_, t)) in Checker<'p>::check_array_repeat`, as of b3dd1345, under which `7` stayed an `Int` and the `let` was W-Type @5) Element 1 is 7.
//~ OUTCOME value 7
fn main() -> Int {
    let a: Array[2] u8 = array_repeat(7, 2usize);
    from<u8, Int>(array_get(&a, 1usize))
}
