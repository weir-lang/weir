// corpus.md §5.K.52 A-pool-reused-slot-no-table-growth ✅ R-GenCheck: a pool whose 16-slot table is full reuses a freed slot without growing the table
// (kills `src/interp/region.rs:22:9: replace PoolTable::fresh_slot -> bool with true`) Seventeen backing allocations (the nodes and the first table), then after `reuse` one for the new node and none for a table (value 0).
//~ OUTCOME value 0
//~ TRACE alloc, alloc, alloc, alloc, alloc, alloc, alloc, alloc, alloc, alloc, alloc, alloc, alloc, alloc, alloc, alloc, alloc, free, reuse, alloc, done, free, free, free, free, free, free, free, free, free, free, free, free, free, free, free, free, free
struct B: forget copy { x: Int }
handler Trace[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { event("alloc"); up.alloc(l) }
    tail free(m: Mem[_]) { event("free"); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    with t = Trace[al] {
        let p = pool[t]();
        let g = gen_new(p, B { x: 0 });
        for i in 1..16 { let h = gen_new(p, B { x: i }); () };
        let b = gen_free[pn](p, g);
        event("reuse");
        let h = gen_new(p, B { x: 9 });
        event("done");
        destroy p;
        b.x
    }
}
