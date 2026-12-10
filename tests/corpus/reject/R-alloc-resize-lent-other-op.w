// corpus.md §5.W.2 R-alloc-resize-lent-other-op ❌ R-UnsafeScope: a `resize` clause forwards the block it was lent to an op named `resize` of an effect other than `Alloc`, whose clause swaps it for a kept block and frees it

// Decision 832: the clause of an `Alloc`'s `resize` is held to forwarding `m` only to another `Alloc`'s `resize`, whose clause is held to the same; `Lend`'s clause is not, so handing `m` to `ev.resize` is R-UnsafeScope at the perform (`check_perform`), which the syntactic walk admits by the op's name alone. Run unchecked, the root's `free` fires `raw`.
//~ ERROR R-UnsafeScope @34
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
effect Lend {
    tail op keep(m: Mem[_]) -> Unit;
    tail op resize(m: &mut Mem[_], l: Layout) -> Unit;
}
handler Taker[up: Alloc](mut kept: Option<Mem[_]>) for Lend region up {
    tail keep(m: Mem[_]) {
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
handler Swap[up: Alloc, ev: Lend] for Alloc region up {
    fallible alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { ev.keep(m) }
    tail resize(m: &mut Mem[_], l: Layout) { ev.resize(m, l) }
}
fn main[al: Alloc]() -> Int {
    with e = Taker[al](None<Mem[_]>()) {
        with a = Swap[al, e] {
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
}
