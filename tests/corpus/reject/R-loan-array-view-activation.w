// corpus.md §5.S.4 R-loan-array-view-activation ❌ R-Loan: `array_view_mut` reserves the array until the call, but a shared view of that array passed to the same call is still live at activation (decision 14974)
// A-loan-shared-two-phase-byte-set-block reads before activation. Here the read follows the write.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
fn both[p: Panic](dst: &mut Slice u8, src: &Slice u8) -> u8 {
    byte_set[p](dst, 0usize, 9u8);
    byte_at[p](src, 0usize)
}
fn main[p: Panic]() -> u8 {
    let a = [1u8];
    both[p](array_view_mut(&mut a), array_view(&a))
}
