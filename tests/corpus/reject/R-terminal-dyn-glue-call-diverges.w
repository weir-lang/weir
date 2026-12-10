// corpus.md §5.O.1 R-terminal-dyn-glue-call-diverges ❌ R-Conform: a `terminal` clause destroys a tracked arena whose value's drop glue calls a looping box
// Decision 2590: the glue's call of the box is charged where the glue runs, the `destroy t`, through the divergence call graph's reach of `Notify`'s glue, which had no atom for a `dyn` call. Unchecked, the box's `loop` exhausts the fuel inside the glue.
//~ ERROR R-Conform @9
//~ UNCHECKED inconclusive fuel
struct Notify: destruct { f: Box[home] dyn fn() -> Unit } drop { let g = &self.f; g() }
effect K { terminal op die() -> !; }
handler Die[f: Fatal, al: Alloc] for K {
    terminal die() {
        let t = tracked_arena[al]();
        with t {
            let g = dyn[t.alloc] || -> Unit { loop {} };
            let n = alloc_ref(t, Notify { f: g });
        };
        destroy t;
        f.fatal("x")
    }
}
fn main[f: Fatal, al: Alloc]() -> Unit {
    with k = Die[f, al] { k.die() }
}
