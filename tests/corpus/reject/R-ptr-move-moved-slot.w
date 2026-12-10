// corpus.md §5.W.2 R-ptr-move-moved-slot ❌ R-UnsafeScope: after `ptr_move` shifts non-copy slots 0..2 up to 1..3, slot 0 is moved out; reading it is a `ptr_read` outside `unsafe`, and unchecked the read of the moved-out slot fires the `raw` monitor (decision 3900)
// The `unsafe` block is accepted: what it leaves uninitialised is its obligation, which the `raw` monitor checks at the read (core.md §8.20).
//~ ERROR R-UnsafeScope @13
//~ UNCHECKED violation raw
struct A: forget { v: Int }
fn main[al: Alloc]() -> Int {
    let q = alloc_raw<A>[al](3usize);
    unsafe {
        ptr_write(q, A { v: 1 });
        ptr_write(ptr_offset(q, 1usize), A { v: 2 });
        ptr_move(q, ptr_offset(q, 1usize), 2usize)
    };
    let a = ptr_read(q);
    a.v
}
