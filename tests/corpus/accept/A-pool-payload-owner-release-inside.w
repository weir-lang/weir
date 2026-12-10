// corpus.md §5.K.155 A-pool-payload-owner-release-inside ✅ R-pool-payload-owner-release's neighbour: the pool holding `Some<Arena>(a)` is released inside the `with` of `a`'s backing
// Decision 2942. `q` depends on `t` through its payload, and `destroy q` runs while `t` is active, so the arena's release reaches a live backing (value 0).
//~ OUTCOME value 0
handler Trace[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn main[al: Alloc]() -> Int {
    with t = Trace[al] {
        let q = pool[al]();
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        let n = gen_new(q, Some<Arena>(a));
        destroy q;
        ()
    };
    0
}
