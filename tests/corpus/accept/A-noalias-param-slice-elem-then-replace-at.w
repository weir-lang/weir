// corpus.md §5.S.6 A-noalias-param-slice-elem-then-replace-at ✅ value 22: a marked `&mut` slice's element is written through the `&mut` `index_mut_checked` makes, then replaced by `replace_at_checked`, whose `ptr_write` goes through a raw pointer (decision 9130)
// The write through `e` is based on `s` (`Value::Ptr::via`), and so is `replace_at`'s `ptr_write`: its pointer is `slice_ptr(&*s)`'s, which carries `s`'s tag. Its `raw_put` stamps the slot by walking a place of its own, which set the walk's tag to the root's, so the second record of the write (the value's fields, `race` after `raw_put`) was by another route: with `e`'s write based on `s`, `noalias` fired on this accepted program at the `ptr_write` until `raw_put` kept the access's tag (spikes/r8900-noalias-elem/, the `slice` holder's `write` rows); a raw access goes through its pointer's tag (decision 9135).
//~ OUTCOME value 22
use std::slice::{index_mut_checked as elem_mut, replace_at_checked as put_at};
fn f[p: Panic](s: &mut Slice Int) -> Int {
    let e = elem_mut<Int>[p](s, 0usize);
    *e = 22;
    put_at<Int>[p](s, 0usize, 3)
}
fn main[p: Panic]() -> Int { let n = [1, 2]; f[p](array_view_mut(&mut n)) }
