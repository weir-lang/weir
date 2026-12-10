// corpus.md §5.D.1 A-pool-set-stale-raise-forget ✅ A stale `gen_set` under a `raise` `Panic`: the arena owner it was handed needs no `destroy`, so the abort unwinds it with the frame (trace `caught`)
//~ OUTCOME value ()
//~ TRACE caught
handler CatchPanic for Panic { raise panic(m: Str) { event("caught") } }
fn main[al: Alloc, pr: Panic]() -> Unit {
    let p = pool[al](); let g: Gen[p] Arena = gen_new(p, arena[al]());
    let g2 = g; let back = gen_free[pr](p, g);
    with pn = CatchPanic { let old = gen_set[pn](g2, arena[al]()); event("set") };
    destroy p
}
