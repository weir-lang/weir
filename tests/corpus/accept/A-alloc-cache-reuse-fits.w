// corpus.md §5.W.2 A-alloc-cache-reuse-fits ✅ R-UnsafeScope: a safe allocator keeps the block given back and hands it out again only to a request no larger and no more aligned than any it asked its backing for, so the block it reuses fits (value 11, trace `reuse`)

// Every block `Reuse` holds came from `up.alloc` of a request at least `self.size` bytes and `self.align`-aligned, so a request within both fits whichever block is kept: the 32-byte `Big` block serves the 8-byte `Small`, and the run ends in a value (decision 668).
//~ OUTCOME value 11
//~ TRACE reuse
struct Small: forget {
    a: Int,
}
struct Big: forget {
    a: Int,
    b: Int,
    c: Int,
    d: Int,
}
handler Reuse[up: Alloc](mut kept: Option<Mem[_]>, mut size: usize, mut align: usize) for Alloc region up {
    fallible alloc(l: Layout) {
        if if l.size <= self.size { l.align <= self.align } else { false } {
            match replace(&mut self.kept, None<Mem[_]>()) {
                Some(m) => {
                    event("reuse");
                    m
                },
                None => {
                    self.size = l.size;
                    self.align = l.align;
                    up.alloc(l)
                },
            }
        } else {
            if l.size < self.size {
                self.size = l.size;
            } else { () };
            if l.align < self.align {
                self.align = l.align;
            } else { () };
            up.alloc(l)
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
    with c = Reuse[al](None<Mem[_]>(), 4096usize, 4096usize) {
        let b = new[c] Big { a: 1, b: 2, c: 3, d: 4 };
        destroy b;
        let s = new[c] Small { a: 5 };
        let t = new[c] Small { a: 6 } on_abort {
            destroy s;
        };
        let r = s.a +% t.a;
        destroy s;
        destroy t;
        r
    }
}
//| struct Small: forget { a: Int }
//| struct Big: forget { a: Int, b: Int, c: Int, d: Int }
//| handler Reuse(mut kept: Option<Mem>, mut size: usize, mut align: usize) for Alloc in up with up: Alloc {
//|     fn alloc(l: Layout) {
//|         if l.size <= self.size && l.align <= self.align {
//|             match replace(&mut self.kept, None) {
//|                 Some(m) => { event("reuse"); m },
//|                 None => {
//|                     self.size = l.size;
//|                     self.align = l.align;
//|                     up.alloc(l)
//|                 },
//|             }
//|         } else {
//|             if l.size < self.size { self.size = l.size; } else { () }
//|             if l.align < self.align { self.align = l.align; } else { () }
//|             up.alloc(l)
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
//|     with c = Reuse(None, 4096usize, 4096usize) {
//|         let b = new[c] Big { a: 1, b: 2, c: 3, d: 4 };
//|         destroy b;
//|         let s = new[c] Small { a: 5 };
//|         let t = new[c] Small { a: 6 };
//|         let r = s.a +% t.a;
//|         destroy s;
//|         destroy t;
//|         r
//|     }
//| }
