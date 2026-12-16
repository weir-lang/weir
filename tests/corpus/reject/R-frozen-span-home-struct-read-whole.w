// corpus.md §5.K.203 R-frozen-span-home-struct-read-whole ❌ R-Loan: a byte stored through a span of a struct's byte array field while a shared borrow of the struct is live, then the struct copied whole through it; the store writes the span's home, so every object it lies in is written
// `byte_put(p, …)` writes through `p`, which holds the loan `&mut s.b`, and ends `w`'s loan of `s` (R-Loan clause 15), so `*w` is R-Loan. Unchecked, the span names its byte array but not where it lives: `slice_mut` recorded `s.b` (`M::homes`), and the store stamps that place and `s`'s object (`stamp_bytes`, decision 6700), which the whole read of `*w` checks (the slot's held stamp). Kills `M::home` returning `None` and the deleted `Root::Span(..)` arm of `span_mut_arg` (decision 6702): either stamps the byte array object alone, which a read of `s` whole does not see.
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
struct S: forget copy { b: Array[4] u8, k: u8 }
fn main() -> u8 {
    let s = S { b: array_repeat(0u8, 4), k: 1u8 };
    let p = slice_mut(array_view_mut(&mut s.b), 0usize, 2usize);
    let w = &s;
    byte_put(p, 0usize, 7u8);
    let t = *w;
    t.k
}
