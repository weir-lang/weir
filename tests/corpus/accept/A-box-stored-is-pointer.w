// corpus.md §5.K.14 A-box-stored-is-pointer ✅ R-DropRow: a box stored in an `Rc` cell, a pool node or a tracked arena is a pointer: its holder's `alloc` gets a pointer's layout, and its release frees the box through the `Free` at the destroy site (trace `alloc, 16, alloc, 24, free, free, alloc, 16, alloc, 8, alloc, other, free, free, free, alloc, 16, alloc, other, free, free`)
// `rc[t](b)` with `b: Box[_] Big` (16 bytes) places a cell of the header and one pointer (16 + 8 = 24), not of `Big`, and its last handle's glue frees the box through `t`, which serves `_`, then the cell. `gen_new(p, c)` makes a node holding the pointer (8), then the pool's slot table, and releasing `p` frees the box through `t` (16), then the node and the table. `alloc_ref(a, d)` into a tracked arena stores the pointer, and releasing `a` frees the box through `t` before the chunk. The interpreter had laid out and stored a box as its pointee, and native `Rc` glue had freed no box in the cell's own region (integration of decisions 637 and 638; native differential over the corpus).
//~ OUTCOME value 2
//~ TRACE alloc, 16, alloc, 24, free, free, alloc, 16, alloc, 8, alloc, other, free, free, free, alloc, 16, alloc, other, free, free
struct Big: forget { a: Int, b: Int }
fn say(n: usize) -> Unit { if n == 16usize { event("16") } else { if n == 24usize { event("24") } else { if n == 8usize { event("8") } else { event("other") } } } }
handler Trace[up: Alloc] for Alloc region up { tail alloc(l: Layout) { event("alloc"); say(l.size); up.alloc(l) } tail free(p: Mem[_]) { event("free"); up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[alloc: Alloc]() -> Int {
    with t = Trace[alloc] {
        let b = new[t] Big { a: 1, b: 2 };
        let r = rc[t](b);
        let x = (**r).a;
        destroy r;
        let c = new[t] Big { a: 2, b: 3 };
        let p = pool[t]();
        let g = gen_new(p, c);
        destroy p;
        let d = new[t] Big { a: 3, b: 4 };
        let a = tracked_arena[t]();
        let q = alloc_ref(a, d);
        let y = (**q).a;
        destroy a;
        x +% y -% 2
    }
}
