// corpus.md §5.K R-store-iter-param-held-element ❌ R-Store: `nx` stores a borrow of its by-value parameter `u` into the iterator it is handed, beside returning an element borrow of the list the iterator holds
// (kills `src/check/targets.rs: replace && with || in Ctx::through_held`; decision 15325, review of round r15312) `through_held` admits each `Element` or holder node once; with `||` it re-pushes seen element nodes, and here the result's element node reaches the parameter `u`, adding a second report (R-Escape: the result borrows `u`). Only R-Store at the store is the verdict. Static only.
//~ ERROR R-Store @12
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::get_ref as buf_ref};
struct List<T>: destruct { vals: Buf<T> }
struct Iter: forget { list: &List<Int>, p: &Int, i: usize }
fn nx(it: &mut Iter, u: Int) -> Option<&Int> {
    let l = it.list;
    let i = it.i;
    if i < l.vals.len {
        let v = buf_ref<Int>(&l.vals, i);
        it.p = &u;
        return Some<&Int>(v)
    } else { () };
    None<&Int>()
}
fn main() -> Int { 0 }
