// corpus.md §5.K.151 A-loan-excl-reborrow-through-loan-kept ✅ R-Loan: `keep(&mut **pp)` hands `v`'s storage, not the loan `pp` reaches it through: re-pointing `r` after the call ends no loan `v` holds
// The write-back leaves out what the argument's place is reached through and its loans (`*pp`, the loan `&mut r`), as it leaves out its own storage's: a callee handed `&mut **pp` reaches only what `v` holds. Before, `v` gained the loan `&mut r`, and `r = &mut v2` was R-Loan at the write and at `keep(r)` (a wrong rejection, found by the mutation pass's survivor in `Checker::write_back`; decision 1541). Value 1.
//~ OUTCOME value 1
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
fn keep(v: &mut Buf<&Int>) -> Unit { () }
fn main[a: Alloc, fr: Free]() -> usize {
    let x = 1;
    let v = buf_with_capacity<&Int>[a](1usize);
    buf_push<&Int>[a](&mut v, &x);
    let v2 = buf_with_capacity<&Int>[a](1usize);
    let r = &mut v;
    let pp = &mut r;
    keep(&mut **pp);
    r = &mut v2;
    keep(r);
    let n = v.len;
    destroy[fr] v;
    destroy[fr] v2;
    n
}
