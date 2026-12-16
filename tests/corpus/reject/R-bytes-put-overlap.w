// corpus.md §5.Z.2 R-bytes-put-overlap ❌ R-Loan

// `put_bytes` writes `b` while its source view reads `b`: one call receives a writer and a reader of the same storage. R-Spawn clause 15 rejects this statically, as it rejects `two(&mut x, &x)` over `Int`; no built-in is exempt. The run is defined (the copy is taken first), so no dynamic monitor is violated.
//~ ERROR R-Loan @7
fn main[p: Panic]() -> Int {
    let b: Array[8] u8 = array_repeat(0u8, 8);
    let at = put_bytes[p](array_view_mut(&mut b), 2, slice[p](array_view(&b), 0, 4));
    if at == 6usize { 1 } else { 0 }
}
