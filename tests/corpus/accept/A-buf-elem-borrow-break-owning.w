// corpus.md §5.W.4 A-buf-elem-borrow-break-owning ✅ W-ExplicitDrop × element nodes: a `break` taken while an element of a `Buf<Box[heap] Item>` is borrowed joins one path that lent the element with one that did not
// The `Element` node `buf_ref` lends stands for elements of the buffer and carries their type, `Box[heap] Item`, which needs destruction; it owns no value, so the join at the loop's exit owes it nothing (decision 628). Before, the paths into the join disagreed on the node and the join reported it consumed on only one of them (review probe `i01_min`).
//~ OUTCOME value 1
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref as buf_ref};
struct Item: destruct {
    key: Int,
}

fn first_big(v: &Buf<Box[heap] Item>[heap]) -> usize {
    let j = 0usize;
    loop {
        if j >= v.len { break } else { () };
        let a = buf_ref<Box[heap] Item>(v, j);
        if a.key > 2 { break } else { () };
        j = j +% 1usize;
    };
    j
}

fn main[al: Alloc, f: Free]() -> usize {
    let v = buf_with_capacity<Box[heap] Item>[al](2usize);
    buf_push<Box[heap] Item>[al](&mut v, new[al] Item { key: 1 }) on_abort { destroy[f] v; };
    buf_push<Box[heap] Item>[al](&mut v, new[al] Item { key: 3 }) on_abort { destroy[f] v; };
    let r = first_big(&v);
    destroy[f] v;
    r
}
