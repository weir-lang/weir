// corpus.md §5.W.15 R-shift-amount-signed-other ❌ W-Type: a scalar shift's amount is its operand's type or an unsigned fixed-width type (decision 9422); an `i32` amount does not shift a `u64`, and an unsigned one does not shift a float
//~ ERROR W-Type @5
//~ ERROR W-Type @6
fn main[p: Panic]() -> u64 {
    let a = shl[p](1u64, 3i32);
    let b = shl[p](1.5, 3u8);
    a
}
