// corpus.md §5.W.2 A-alloc-resize-swap-halts ✅ R-UnsafeScope: `unsafe` code in a `resize` clause swaps a block it kept for the one it was lent: the block read back after the clause is at another address, and the run halts instead of leaving `v`'s elements in a block the handler now owns (decisions 668, 832)

// `resize(m: &mut Mem[_], l)` returns nothing; whether the allocation grew is read from `*m` after the clause: another address halts, else it grew iff `*m` holds `l.size` bytes. Before decision 668 the swapped-in block was lost and the caller kept its elements in the block the handler held (`violation[raw]` at a double `free`, a double free natively). `*m` is the storage of the caller's live allocation, so taking it out is the `unsafe` code's obligation: outside `unsafe` the swap is R-UnsafeScope, since the clause could free it before the read-back (R-alloc-resize-swap-frees, decision 832).
//~ OUTCOME halt "an allocator's `resize` replaced the block it was lent"
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_checked as buf_get_checked};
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
            Some(cached) => {
                let old = unsafe { replace(m, cached) };
                match replace(&mut self.kept, Some<Mem[_]>(old)) {
                    Some(x) => up.free(x),
                    None => (),
                }
            },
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
fn main[al: Alloc, p: Panic]() -> Int {
    with a = Swap[al](None<Mem[_]>()) {
        let t: Buf<Int>[_] = buf_with_capacity<Int>[a](0usize);
        buf_push<Int>[a](&mut t, 7) on_abort {
            destroy t;
        };
        destroy t;
        let v: Buf<Int>[_] = buf_with_capacity<Int>[a](0usize);
        let i = 0;
        loop {
            if i < 4 {
                buf_push<Int>[a](&mut v, i);
                i = i +% 1;
            } else { break }
        } on_abort {
            destroy v;
        };
        let r = buf_get_checked<Int>[p](&v, 3usize);
        destroy v;
        r
    }
}
