// corpus.md §5.Z.1 A-bytes-copy ✅ W-Move: a `Array[n] u8` is `copy`, as an array of any other `copy` element is: a by-value use copies its `n` bytes and the local stays usable (decision 4865, which flipped this program, R-bytes-copy before it)
// `take(b)` twice (1, 1); `c` is a copy of `b`, so writing `c` (9) leaves `b`; a `slice_mut` view of `b` lives across `take(b)` (1) and the write through it shows in `b` after (5), as the element borrow `e` of the `Array[2] u16` `a` lives across `total(a)` (3, then 9); a `for` body uses `b` by value each pass (15). Value 159351911.
//~ OUTCOME value 159351911
fn take(c: Array[4] u8) -> Int { from<u8, Int>(byte_at(array_view(&c), 0usize)) }
fn total(a: Array[2] u16) -> Int { from<u16, Int>(array_get(&a, 0usize)) +% from<u16, Int>(array_get(&a, 1usize)) }
fn main[p: Panic]() -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    byte_set(array_view_mut(&mut b), 0usize, 1u8);
    let x = take(b);
    let y = take(b);
    let c = b;
    byte_set(array_view_mut(&mut c), 0usize, 9u8);
    let v = slice_mut[p](array_view_mut(&mut b), 0, 2);
    let z = take(b);
    byte_set[p](v, 0, 5u8);
    let a = [1u16, 2u16];
    let e = array_mut(&mut a, 0usize);
    let t = total(a);
    *e = 7u16;
    let n = 0;
    for i in 0..3 { n = n +% take(b) };
    x +% y *% 10 +% take(c) *% 100 +% z *% 1000 +% take(b) *% 10000 +% t *% 100000 +% total(a) *% 1000000 +% n *% 10000000
}
