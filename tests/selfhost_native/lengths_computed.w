// Lengths that are computed: by a function that loops, a `for` that skips, a size of a struct whose own
// field is of such a length, a number that wraps in its type, and a type parameter's size.
const fn pick[p: Panic](k: usize) -> usize {
    if k == 0usize { return 0usize } else { () };
    loop {
        if k > 5usize { break k } else { () };
        k = add[p](k, 2usize)
    }
}
const K: usize = add[Panic](pick[Panic](3usize), 1usize);
struct Slot: forget copy { a: u8, b: u64, c: Array[K] u16 }
const N: usize = div[Panic](4080usize, size_of<Slot>());
const SUM: usize = {
    let s = 0usize;
    for i in 0usize..=5usize {
        if i == 3usize { continue } else { () };
        s = add[Panic](s, i)
    };
    s
};
const U: u8 = 200u8 +% 100u8;
const LEN: usize = add[Panic](str_len("hello"), from<u8, usize>(U));
const fn twice<T: forget copy>() -> usize { size_of<T>() *% 2usize }
const TWO: usize = twice<Slot>();
struct Page: forget { slots: Array[N] Slot, tail: Array[SUM] u8 }
fn count<T: forget copy>(a: &Slice T) -> usize { a.len }
fn main[p: Panic]() -> usize {
    let s = Slot { a: 1u8, b: 2u64, c: array_repeat(3u16, K) };
    let g = Page { slots: array_repeat(s, N), tail: array_repeat(0u8, SUM) };
    let last = array_get[p](&g.slots, 125usize);
    let two: Array[TWO] u8 = array_repeat(1u8, TWO);
    let e: Array[LEN] u32 = array_repeat(4u32, LEN);
    N *% 1000000usize +% count<u8>(array_view(&two)) *% 688usize
        +% count<u32>(array_view(&e)) *% from<u16, usize>(array_get[p](&last.c, 5usize))
        +% count<u8>(array_view(&g.tail))
}
