// fallible: four `push`es; fallibility is chosen by the caller.
//
// The caller decides what an allocation failure means. `Fallible` re-declares
// `alloc` at `fallible` kind over the root `Alloc` (docs/core-examples.md §8): a
// request for more than three slots aborts to the handler, and the whole
// `with` evaluates to `Err(-1)`. `buf_push` allocates before it writes, so a
// refused growth leaves the buffer as it was: the earlier pushes are kept, and
// the refused element is destroyed by `buf_push`'s guard (its drop glue runs)
// rather than stored. `Dev` has drop glue, so the destruction shows in the trace.
// `../fallible.weir` is the same program in surface syntax.
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::get_ref as buf_ref};

struct Dev: destruct { id: Int } drop { event("dev destroyed") }

handler Fallible[up: Alloc] for Alloc region up {
    fallible alloc(l: Layout) {
        if l.size > 24 { event("allocation refused"); abort(Err<Unit, Int>(0 -% 1)) } else { up.alloc(l) }
    } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}

fn main[al: Alloc]() -> Int {
    let v = buf_with_capacity<Dev>[al](0);
    // Capacity grows 0 → 1 → 3 → 7; the growth to 7 slots is refused, so the fourth device is destroyed.
    let r = with f = Fallible[al] {
        buf_push<Dev>[f](&mut v, Dev { id: 1 });
        buf_push<Dev>[f](&mut v, Dev { id: 2 });
        buf_push<Dev>[f](&mut v, Dev { id: 3 });
        buf_push<Dev>[f](&mut v, Dev { id: 4 });
        Ok<Unit, Int>(())
    };
    match r {
        Ok(_) => event("all pushed"),
        Err(_) => event("push refused"),
    };
    let total = 0;
    for j in 0usize..v.len {
        let d = buf_ref<Dev>(&v, j);
        total = total +% d.id
    };
    destroy v;
    total
}

// `weir run examples/core/fallible.w` prints:
//> outcome: value 6
//> trace: allocation refused, dev destroyed, push refused, dev destroyed, dev destroyed, dev destroyed
