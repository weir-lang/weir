// corpus.md §5.W.2 A-alloc-cache-misaligned-halts ✅ R-UnsafeScope: a kept 9-byte block at byte 1 of a `FixedBuffer` is large enough for an 8-byte, 8-aligned request but not aligned for it, and the run halts (decision 668)

// The fit check is the size and the alignment: `Nine` is `[1, 10)`, after the 1-byte `Small`, and `Word` needs 8 bytes at a multiple of 8 (advrev4 StorageReview cache_misalign, whose kept block was also too small).
//~ OUTCOME halt "an allocator returned a block that does not fit its request"
use std::alloc::{FixedBuffer};
struct Small: forget {
    a: u8,
}
struct Nine: forget {
    a: u8,
    b: u8,
    c: u8,
    d: u8,
    e: u8,
    f: u8,
    g: u8,
    h: u8,
    i: u8,
}
struct Word: forget {
    a: Int,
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
    tail resize(m: &mut Mem[_], l: Layout) { () }
    finally {
        match self.kept {
            Some(m) => up.free(m),
            None => (),
        }
    }
}
fn main[pr: Process]() -> Int {
    let buf = array_repeat(0u8, 32usize);
    with fb = FixedBuffer[pr](array_view_mut(&mut buf), 0usize) {
        let k: Option<Mem[fb]> = None<Mem[fb]>();
        with h = Cache[fb](k) {
            let s = new[h] Small { a: 1u8 };
            let n = new[h] Nine { a: 1u8, b: 2u8, c: 3u8, d: 4u8, e: 5u8, f: 6u8, g: 7u8, h: 8u8, i: 9u8 } on_abort {
                destroy s;
            };
            destroy n;
            let w = new[h] Word { a: 7 } on_abort {
                destroy s;
            };
            let r = w.a;
            destroy w;
            destroy s;
            r
        }
    }
}
//| struct Small: forget { a: u8 }
//| struct Nine: forget { a: u8, b: u8, c: u8, d: u8, e: u8, f: u8, g: u8, h: u8, i: u8 }
//| struct Word: forget { a: Int }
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
//|     fn resize(m: &mut Mem, l: Layout) { () }
//|     finally {
//|         match self.kept {
//|             Some(m) => up.free(m),
//|             None => (),
//|         }
//|     }
//| }
//| fn main() -> Int with Process {
//|     let buf = [0u8; 32];
//|     with fb = FixedBuffer(&mut buf, 0) {
//|         let k: Option<Mem in fb> = None;
//|         with h = Cache[fb](k) {
//|             let s = new[h] Small { a: 1u8 };
//|             let n = new[h] Nine { a: 1u8, b: 2u8, c: 3u8, d: 4u8, e: 5u8, f: 6u8, g: 7u8, h: 8u8, i: 9u8 };
//|             destroy n;
//|             let w = new[h] Word { a: 7 };
//|             let r = w.a;
//|             destroy w;
//|             destroy s;
//|             r
//|         }
//|     }
//| }
