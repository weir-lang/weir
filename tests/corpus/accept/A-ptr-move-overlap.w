// corpus.md §5.W.2 A-ptr-move-overlap ✅ R-UnsafeScope: `ptr_move` moves overlapping slot ranges inside one allocation, up and down, of a `copy` `Int` and of a non-copy struct (decision 3900)
// `Int` slots 1 2 3 4 5 move 0..3 up to 1..4 (1 1 2 3 5), then 2..5 down to 0..3 (2 3 5 3 5): 23535. `A` slots 1 2 3 4 _ move 0..4 up to 1..5, slot 0 moved out and refilled with 5, which is read out before 1..5 move down to 0..4 (1 2 3 4 _): 51234. Moved in the wrong direction the overlap would repeat a slot (1 1 1 1 5, 5 3 5 3 5) or read a moved-out one.
//~ OUTCOME value 2353551234
struct A: forget { v: Int }
fn main[al: Alloc, f: Free]() -> Int {
    let b = alloc_raw<Int>[al](5usize);
    let q = alloc_raw<A>[al](5usize);
    unsafe {
        ptr_write(b, 1);
        ptr_write(ptr_offset(b, 1usize), 2);
        ptr_write(ptr_offset(b, 2usize), 3);
        ptr_write(ptr_offset(b, 3usize), 4);
        ptr_write(ptr_offset(b, 4usize), 5);
        ptr_move(b, ptr_offset(b, 1usize), 3usize);
        ptr_move(ptr_offset(b, 2usize), b, 3usize);
        let c = ptr_read(b) *% 10000 +% ptr_read(ptr_offset(b, 1usize)) *% 1000
            +% ptr_read(ptr_offset(b, 2usize)) *% 100 +% ptr_read(ptr_offset(b, 3usize)) *% 10
            +% ptr_read(ptr_offset(b, 4usize));
        free_raw[f](b, 5usize);
        ptr_write(q, A { v: 1 });
        ptr_write(ptr_offset(q, 1usize), A { v: 2 });
        ptr_write(ptr_offset(q, 2usize), A { v: 3 });
        ptr_write(ptr_offset(q, 3usize), A { v: 4 });
        ptr_move(q, ptr_offset(q, 1usize), 4usize);
        ptr_write(q, A { v: 5 });
        let x = ptr_read(q).v;
        ptr_move(ptr_offset(q, 1usize), q, 4usize);
        let n = x *% 10000 +% ptr_read(q).v *% 1000 +% ptr_read(ptr_offset(q, 1usize)).v *% 100
            +% ptr_read(ptr_offset(q, 2usize)).v *% 10 +% ptr_read(ptr_offset(q, 3usize)).v;
        free_raw[f](q, 5usize);
        c *% 100000 +% n
    }
}
