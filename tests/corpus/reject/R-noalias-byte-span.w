// corpus.md §5.S.6 R-noalias-byte-span ❌ R-Loan: an `&mut Slice u8` view of bytes 1 to 3 handed beside a closure writing byte 2 through the whole buffer (decision 7973)
// `slice_mut` views bytes `1 .. 3` (`Slot::Span`): the footprint is that range of `k`, not all of it. Unchecked, `g` writes the view's byte 1, `k`'s byte 2, then `f()` writes byte 2 through `b`, and `g` reads it through `a`: `noalias`.
//~ ERROR R-Loan @6
//~ UNCHECKED violation noalias
fn g[p: Panic](a: &mut Slice u8, f: fn() -> Unit) -> Int { byte_set[p](a, 1usize, 1u8); f(); from<u8, Int>(byte_at[p](&*a, 1usize)) }
fn main[p: Panic]() -> Int { let k: Array[4] u8 = array_repeat(0u8, 4); let b = &mut k; let a = slice_mut[p](array_view_mut(&mut k), 1usize, 3usize); g[p](a, || -> Unit { byte_set(array_view_mut(b), 2usize, 2u8) }) }
