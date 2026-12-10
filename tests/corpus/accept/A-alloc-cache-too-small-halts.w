// corpus.md §5.W.2 A-alloc-cache-too-small-halts ✅ R-UnsafeScope: a safe allocator keeps the block given back and hands it to a larger request: the 8-byte block does not fit the 32-byte value, and the run halts where it would become storage (decision 668)

// A `Mem` carries its address and its size, and safe code can keep one in handler state (`Option<Mem>`) and hand it out again, so whether a block fits its request is a run-time fact, checked where a handler's block becomes storage: at least `l.size` bytes at an `l.align`-aligned address, else the run halts. Before decision 668 the 8-byte block took the 32-byte value (`violation[raw]` in the interpreter, a heap overrun natively: advrev4 AttackAlloc c1, StorageReview cache_small).
//~ OUTCOME halt "an allocator returned a block that does not fit its request"
struct Small: forget {
    a: Int,
}
struct Big: forget {
    a: Int,
    b: Int,
    c: Int,
    d: Int,
}
handler Cache[up: Alloc](mut kept: Option<Mem[_]>) for Alloc region up {
    fallible alloc(l: Layout) {
        match replace(&mut self.kept, None<Mem[_]>()) {
            Some(m) => m,
            None => up.alloc(l),
        }
    }
    tail free(m: Mem[_]) {
        match replace(&mut self.kept, Some<Mem[_]>(m)) {
            Some(old) => up.free(old),
            None => (),
        }
    }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
    finally {
        match self.kept {
            Some(m) => up.free(m),
            None => (),
        }
    }
}
fn main[al: Alloc]() -> Int {
    with c = Cache[al](None<Mem[_]>()) {
        let s = new[c] Small { a: 1 };
        destroy s;
        let b = new[c] Big { a: 1, b: 2, c: 3, d: 4 };
        let r = b.d;
        destroy b;
        r
    }
}
//| struct Small: forget { a: Int }
//| struct Big: forget { a: Int, b: Int, c: Int, d: Int }
//| handler Cache(mut kept: Option<Mem>) for Alloc in up with up: Alloc {
//|     fn alloc(l: Layout) {
//|         match replace(&mut self.kept, None) {
//|             Some(m) => m,
//|             None => up.alloc(l),
//|         }
//|     }
//|     fn free(m: Mem) {
//|         match replace(&mut self.kept, Some(m)) {
//|             Some(old) => up.free(old),
//|             None => (),
//|         }
//|     }
//|     fn resize(m: &mut Mem, l: Layout) { up.resize(m, l) }
//|     finally {
//|         match self.kept {
//|             Some(m) => up.free(m),
//|             None => (),
//|         }
//|     }
//| }
//| fn main() -> Int with Alloc {
//|     with c = Cache(None) {
//|         let s = new[c] Small { a: 1 };
//|         destroy s;
//|         let b = new[c] Big { a: 1, b: 2, c: 3, d: 4 };
//|         let r = b.d;
//|         destroy b;
//|         r
//|     }
//| }
