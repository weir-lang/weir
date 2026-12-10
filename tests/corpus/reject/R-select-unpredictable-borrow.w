// corpus.md §5.W.24 R-select-unpredictable-borrow ❌ W-Type
// `select_unpredictable` evaluates both operands and drops one, so its type is a scalar whose values hold nothing (`Int`, a fixed-width integer, a float, `Bool`); a borrow carries origins and is refused, and so is a mismatched second operand (decision 3884).
//~ ERROR W-Type @8
//~ ERROR W-Type @9
fn main() -> Int {
    let x = 1;
    let y = 2;
    let r = select_unpredictable(true, &x, &y);
    let s = select_unpredictable(true, 1u8, 2u16);
    0
}
