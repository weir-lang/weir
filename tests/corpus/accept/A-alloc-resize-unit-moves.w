// corpus.md §5.W.2 A-alloc-resize-unit-moves ✅ R-UnsafeScope: a delegating allocator whose `resize` does nothing: the block read back is the one lent, of its old size, so nothing grew and `buf_push` moves the elements (value 39)

// A `resize` clause no longer answers whether it grew the block: the caller reads `*m` back (decision 668). Before, a clause answering `true` without growing anything made the prelude's `buf_push` write past the block (advrev4 AttackAlloc r1).
//~ OUTCOME value 39
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_checked as buf_get_checked};
handler Still[up: Alloc] for Alloc region up {
    fallible alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { () }
}
fn main[al: Alloc, p: Panic]() -> Int {
    with a = Still[al] {
        let v: Buf<Int>[_] = buf_with_capacity<Int>[a](0usize);
        let i = 0;
        loop {
            if i < 40 {
                buf_push<Int>[a](&mut v, i);
                i = i +% 1;
            } else { break }
        } on_abort {
            destroy v;
        };
        let r = buf_get_checked<Int>[p](&v, 39usize);
        destroy v;
        r
    }
}
//| handler Still for Alloc in up with up: Alloc {
//|     fn alloc(l: Layout) { up.alloc(l) }
//|     fn free(m: Mem) { up.free(m) }
//|     fn resize(m: &mut Mem, l: Layout) { () }
//| }
//| fn main() -> Int with Alloc, Panic {
//|     with a = Still {
//|         let v: Buf<Int> = Buf::new();
//|         let i = 0;
//|         while i < 40 {
//|             v.push(i);
//|             i = i +% 1;
//|         }
//|         let r = v[39];
//|         destroy v;
//|         r
//|     }
//| }
