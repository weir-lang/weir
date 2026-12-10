// corpus.md §5.W.2 R-alloc-resize-lent-handed ❌ R-UnsafeScope: a `resize` clause hands the block it was lent to a generic function that swaps it for one the clause kept; whatever takes `m`, outside `unsafe` only an `Alloc`'s `resize` may

// Decision 832's rule is on the clause's uses of `m`, not on `replace`: `exchange<Mem[_]>(m, cached)` takes the caller's live block out of `*m` as `replace(m, cached)` does, and the clause frees it before the read-back after the clause could halt. Run unchecked, the root's `free` fires `raw`.
//~ ERROR R-UnsafeScope @20
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
fn exchange<T: linear>(p: &mut T, x: T) -> T {
    replace(p, x)
}
handler Swap[up: Alloc](mut kept: Option<Mem[_]>) for Alloc region up {
    fallible alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) {
        match replace(&mut self.kept, Some<Mem[_]>(m)) {
            Some(old) => up.free(old),
            None => (),
        }
    }
    tail resize(m: &mut Mem[_], l: Layout) {
        match replace(&mut self.kept, None<Mem[_]>()) {
            Some(cached) => up.free(exchange<Mem[_]>(m, cached)),
            None => (),
        }
    }
    finally {
        match self.kept {
            Some(m) => up.free(m),
            None => (),
        }
    }
}
fn main[al: Alloc]() -> Int {
    with a = Swap[al](None<Mem[_]>()) {
        let t: Buf<Int>[_] = buf_with_capacity<Int>[a](0usize);
        destroy t;
        let v: Buf<Int>[_] = buf_with_capacity<Int>[a](0usize);
        buf_push<Int>[a](&mut v, 7) on_abort {
            destroy v;
        };
        destroy v;
        0
    }
}
