// corpus.md §5.W.18 A-dyn-call-in-glue ✅ R-Dyn: drop glue calls a `dyn` box handed no region handle (trace `notified`)
// R-dyn-call-reads-region's neighbour: the call reads only the regions its arguments reach and its capabilities serve, so a box handed an `Int` adds no `get⟨t⟩` to `Notify`'s glue, and its nodes may live in the tracked arena.
//~ OUTCOME value ()
//~ TRACE notified
struct Notify: destruct { n: Int, f: Box[home] dyn fn(Int) -> Unit } drop { let g = &self.f; g(self.n) }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    with t {
        let f = dyn[t.alloc] |x: Int| -> Unit { event("notified") };
        let n = alloc_ref(t, Notify { n: 1, f: f });
    };
    destroy t
}
