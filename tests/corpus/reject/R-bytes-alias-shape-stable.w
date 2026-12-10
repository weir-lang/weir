// corpus.md §5.Z.1 R-bytes-alias-shape-stable ❌ R-Loan R-Bytes

// Rejected since decision 644: `&mut b` ends the loan of the view `v = slice(&b, …)`: a read through `v` after `byte_set` would see the write (R-Loan, *Exclusivity*). Before: A `&Bytes` view taken before a write through `&mut` to the same `Bytes[n]` sees that write. The length is fixed and nothing moves, so a byte write is a shape-stable scalar write, as for `&Int` (decision 16; decision 389).
//~ ERROR R-Loan @9
fn main[p: Panic]() -> Int {
    let b: Bytes[8] = bytes_new(8);
    let v = slice[p](&b, 0, 4);
    byte_set[p](&mut b, 0, 9u8);
    if byte_at[p](v, 0) == 9u8 { 1 } else { 0 }
}
