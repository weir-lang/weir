// corpus.md §5.W.17 A-generic-sort-unsafe-realtime ✅ a generic in-place insertion `sort<T>` over `Buf<T>` whose `swap` moves elements with `unsafe` `ptr_read`/`ptr_write`, within `realtime`, sorting `Buf<Buf<u8>>` and `Buf<Box<Item>>` (Expressiveness UNVERIFIED: the M6 Core W stdlib can write it; decision 652)
// `swap<T>` requires `i < v.len, j < v.len` and writes element storage only, so it allocates nothing and takes no capability; `sort` re-checks `j < v.len` after each `lt` (a perform handed `&T` forgets `v.len`'s facts) and counts its loops, so it is `realtime` with no `Panic`. Value 1112 (smallest word `[1, 1]`, both sorted, smallest box 2).
//~ OUTCOME value 1112
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get, Buf::index_ref as buf_ref};
effect Lt<T> { tail op lt(a: &T, b: &T) -> Bool; }
handler WordLt for Lt<Buf<u8>[heap]> shared {
    tail lt(a: &Buf<u8>[heap], b: &Buf<u8>[heap]) {
        let r = 2;
        for k in 0usize..a.len {
            if r == 2 {
                if b.len <= k { r = 0 } else {
                    if k < b.len {
                        let x = buf_get<u8>(a, k);
                        let y = buf_get<u8>(b, k);
                        if x < y { r = 1 } else { if y < x { r = 0 } else { () } }
                    } else { () }
                }
            } else { () }
        };
        if r == 2 { a.len < b.len } else { r == 1 }
    }
}
struct Item: forget { k: Int }
handler BoxLt for Lt<Box[heap] Item> shared {
    tail lt(a: &Box[heap] Item, b: &Box[heap] Item) { a.k < b.k }
}
fn exchange<T>(v: &mut Buf<T>[_], i: usize, j: usize) -> Unit requires i < v.len, j < v.len {
    unsafe {
        let pa = ptr_offset(v.data, i);
        let pb = ptr_offset(v.data, j);
        let x = ptr_read(pa);
        let y = ptr_read(pb);
        ptr_write(pa, y);
        ptr_write(pb, x);
    }
}
fn sort<T>[lt: Lt<T> shared](v: &mut Buf<T>[_]) -> Unit within realtime {
    for i in 1usize..v.len {
        let j = i;
        for k in 0usize..i {
            if 0usize < j {
                if j < v.len {
                    let p = sub_proved(j, 1usize);
                    if lt.lt(buf_ref<T>(&*v, j), buf_ref<T>(&*v, p)) {
                        if j < v.len { exchange<T>(v, p, j); j = p } else { () }
                    } else { () }
                } else { () }
            } else { () }
        }
    }
}
fn is_sorted<T>[lt: Lt<T> shared](v: &Buf<T>[_]) -> Bool within realtime {
    let ok = true;
    for i in 1usize..v.len {
        if i < v.len {
            if lt.lt(buf_ref<T>(v, i), buf_ref<T>(v, sub_proved(i, 1usize))) { ok = false } else { () }
        } else { () }
    };
    ok
}
fn word[a: Alloc[heap]](x: u8, y: u8) -> Buf<u8>[heap] {
    let w = buf_with_capacity<u8>[a](2usize);
    buf_push<u8>[a](&mut w, x);
    buf_push<u8>[a](&mut w, y);
    w
}
fn main[a: Alloc, f: Free]() -> Int {
    let words = buf_with_capacity<Buf<u8>[heap]>[a](4usize);
    buf_push<Buf<u8>[heap]>[a](&mut words, word[a](3u8, 1u8));
    buf_push<Buf<u8>[heap]>[a](&mut words, word[a](1u8, 2u8));
    buf_push<Buf<u8>[heap]>[a](&mut words, word[a](2u8, 9u8));
    buf_push<Buf<u8>[heap]>[a](&mut words, word[a](1u8, 1u8));
    let ok = with h = WordLt {
        sort<Buf<u8>[heap]>[h](&mut words);
        is_sorted<Buf<u8>[heap]>[h](&words)
    };
    let first = if 0usize < words.len { let w = buf_ref<Buf<u8>[heap]>(&words, 0usize); if 1usize < w.len { if buf_get<u8>(w, 1usize) == 1u8 { 1000 } else { 0 } } else { 0 } } else { 0 };
    let boxes = buf_with_capacity<Box[heap] Item>[a](3usize);
    buf_push<Box[heap] Item>[a](&mut boxes, new[a] Item { k: 5 });
    buf_push<Box[heap] Item>[a](&mut boxes, new[a] Item { k: 2 });
    buf_push<Box[heap] Item>[a](&mut boxes, new[a] Item { k: 7 });
    let bok = with h = BoxLt {
        sort<Box[heap] Item>[h](&mut boxes);
        is_sorted<Box[heap] Item>[h](&boxes)
    };
    let low = if 0usize < boxes.len { let b = buf_ref<Box[heap] Item>(&boxes, 0usize); b.k } else { 0 };
    destroy[f] words;
    destroy[f] boxes;
    let r = if ok { 100 } else { 0 };
    let s = if bok { 10 } else { 0 };
    r +% s +% low +% first
}
