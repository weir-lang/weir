// corpus.md §5.S.2 R-bytes-slice-of-mut-view-is-shared ❌ W-Type, R-Loan: `slice[p]` handed a `&mut Slice u8` itself, its subview read after a `byte_set` through the writing view
// `slice` takes a shared view (W-Type), and the write ends `s`'s loan (R-Loan). Unchecked, a `slice` is a shared view whatever its operand's access (`bytes_op`), so it freezes the bytes it covers and the read after the write is frozen-referent; were it a writing view as its operand is, the run would end `value 9`.
//~ ERROR W-Type @9
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
fn main[p: Panic]() -> u8 {
    let a = [1u8, 2u8, 3u8];
    let m = array_view_mut(&mut a);
    let s = slice[p](m, 0usize, 2usize);
    byte_set[p](m, 1usize, 9u8);
    byte_at[p](s, 1usize)
}
