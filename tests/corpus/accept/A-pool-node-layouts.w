// corpus.md §5.K.51 A-pool-node-layouts ✅ R-Owner: a pool node is laid out as its value (a `Bool`, a `u16`, a struct, a region owner, a closure), and the slot table, 40 bytes a slot, is taken for 16 slots and then doubled when a fresh slot finds it full (trace `1, t16, 2, t16, 16, t16, 48, t16, 40, t16, 16, t16, t16, t32`)
// Each pool takes its node first, then its first table (640 bytes); the seventeenth `Int` node finds the table full and takes one of 1280 bytes. A tracked arena is 6 words, a pool 5, a closure 2. (kills `value_layout`'s arms and its `Fixed` and owner sizes, and `pool_node`'s table growth)
//~ OUTCOME value 1
//~ TRACE 1, t16, 2, t16, 16, t16, 48, t16, 40, t16, 16, t16, t16, t32
struct Pair: forget { a: Int, b: Int }
fn say(n: usize) -> Unit { if n == 8usize { () } else { if n == 1usize { event("1") } else { if n == 2usize { event("2") } else { if n == 16usize { event("16") } else { if n == 48usize { event("48") } else { if n == 40usize { event("40") } else { if n == 640usize { event("t16") } else { if n == 1280usize { event("t32") } else { event("other") } } } } } } } } }
handler Trace[up: Alloc] for Alloc region up { tail alloc(l: Layout) { say(l.size); up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[al: Alloc]() -> Int {
    with t = Trace[al] {
        let p1 = pool[t]();
        let g1 = gen_new(p1, true);
        let p2 = pool[t]();
        let g2 = gen_new(p2, 3u16);
        let p3 = pool[t]();
        let g3 = gen_new(p3, Pair { a: 1, b: 2 });
        let p4 = pool[t]();
        let g4 = gen_new(p4, tracked_arena[al]());
        let p5 = pool[t]();
        let g5 = gen_new(p5, pool[al]());
        let p6 = pool[t]();
        let g6 = gen_new(p6, |x: Int| -> Int { x });
        let p7 = pool[t]();
        let i = 0;
        loop {
            if i == 17 { break } else { () };
            let g = gen_new(p7, i);
            i = i +% 1
        };
        destroy p1;
        destroy p2;
        destroy p3;
        destroy p4;
        destroy p5;
        destroy p6;
        destroy p7;
        1
    }
}
