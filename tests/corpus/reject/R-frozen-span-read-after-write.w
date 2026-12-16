// corpus.md §5.S.2 R-frozen-span-read-after-write ❌ R-Loan: a shared byte span of `b` used after a byte of `b` was written through `&mut b`; a span reads its object, so it is frozen
// `w = slice(&b, …)` holds the shared loan `&b`, which `byte_set(m, …)` ends (R-Loan clause 15), so `bytes_len(w)` is R-Loan. Unchecked, `w` is a span (`Root::Span`), no handle since decision 6700: the walk of any use of it checks the byte array object's write stamp, which the write set after `w` was cut: frozen-referent naming the byte array.
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
fn main() -> usize {
    let b = array_repeat(0u8, 4);
    let m = &mut b;
    let w = slice(array_view(&b), 0usize, 2usize);
    byte_set(array_view_mut(m), 1usize, 7u8);
    bytes_len(w)
}
