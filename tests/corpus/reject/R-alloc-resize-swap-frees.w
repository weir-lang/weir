// corpus.md §5.W.2 R-alloc-resize-swap-frees ❌ R-UnsafeScope: a `resize` clause swaps the block it was lent for one it kept and frees the old one; `*m` is the storage of the caller's live allocation, which safe code only forwards to an `Alloc`'s `resize`

// Found by mutation (`WEIR_MUT_SEED=20261821` mutant 299516 on A-alloc-resize-swap-halts, expr-replace): `resize(m: &mut Mem[_], l)` borrows the block, but `replace(m, cached)` exchanged it, so the clause owned the block `v`'s elements are in while `v` still held it, and `up.free` gave it back before the read-back after the clause could halt. Run unchecked, the root's `free` fires `raw` (decision 832).
//~ ERROR R-UnsafeScope @17
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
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
            Some(cached) => up.free(replace(m, cached)),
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
//| handler Swap(mut kept: Option<Mem>) for Alloc in up with up: Alloc {
//|     fn alloc(l: Layout) { up.alloc(l) }
//|     fn free(m: Mem) {
//|         match replace(&mut self.kept, Some(m)) {
//|             Some(old) => up.free(old),
//|             None => (),
//|         }
//|     }
//|     fn resize(m: &mut Mem, l: Layout) {
//|         match replace(&mut self.kept, None) {
//|             Some(cached) => up.free(replace(m, cached)),
//|             None => (),
//|         }
//|     }
//|     finally {
//|         match self.kept {
//|             Some(m) => up.free(m),
//|             None => (),
//|         }
//|     }
//| }
//|
//| fn main() -> Int with Alloc {
//|     with a = Swap(None) {
//|         let t: Buf<Int> = Buf::new();
//|         destroy t;
//|         let v: Buf<Int> = Buf::new();
//|         v.push(7);
//|         destroy v;
//|         0
//|     }
//| }
