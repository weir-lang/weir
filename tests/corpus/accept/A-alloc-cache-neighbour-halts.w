// corpus.md §5.W.2 A-alloc-cache-neighbour-halts ✅ R-UnsafeScope: a safe allocator over a `FixedBuffer` hands a kept 8-byte block to a 16-byte request, which would cover the live neighbour, and the run halts (decision 668)

// `s1` is `[0, 8)` and `s2` `[8, 16)`; `s1`'s block is kept, and `Pair` asks 16 bytes. Before decision 668 the interpreter's `raw` monitor found the overlap with `s2`, and native code overwrote `s2` with `p.b` (advrev4 AttackAlloc c2 read 200 for `s2.a`).
//~ OUTCOME halt "an allocator returned a block that does not fit its request"
use std::alloc::{FixedBuffer};
struct Small: forget {
    a: Int,
}
struct Pair: forget {
    a: Int,
    b: Int,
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
fn work[pr: Process](buf: &mut Slice u8) -> Int {
    with fb = FixedBuffer[pr](buf, 0usize) {
        let none: Option<Mem[fb]> = None<Mem[fb]>();
        with c = Cache[fb](none) {
            let s1 = new[c] Small { a: 1 };
            let s2 = new[c] Small { a: 2 } on_abort {
                destroy s1;
            };
            destroy s1;
            let p = new[c] Pair { a: 100, b: 200 } on_abort {
                destroy s2;
            };
            let r = s2.a +% p.b;
            destroy p;
            destroy s2;
            r
        }
    }
}
fn main[pr: Process]() -> Int {
    let buf = array_repeat(0u8, 64usize);
    work[pr](array_view_mut(&mut buf))
}
//| struct Small: forget { a: Int }
//| struct Pair: forget { a: Int, b: Int }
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
//| fn work(buf: &mut [u8]) -> Int with Process {
//|     with fb = FixedBuffer(buf, 0) {
//|         let none: Option<Mem in fb> = None;
//|         with c = Cache[fb](none) {
//|             let s1 = new[c] Small { a: 1 };
//|             let s2 = new[c] Small { a: 2 };
//|             destroy s1;
//|             let p = new[c] Pair { a: 100, b: 200 };
//|             let r = s2.a +% p.b;
//|             destroy p;
//|             destroy s2;
//|             r
//|         }
//|     }
//| }
//| fn main() -> Int with Process {
//|     let buf = [0u8; 64];
//|     work(&mut buf)
//| }
