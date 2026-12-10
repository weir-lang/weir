// corpus.md §5.R.3 R-exec-held-captures-affine-local-strict ❌ R-Bound: a task that captures a non-portable value keeps its spawner `local` and `any`, which the `strict cross` `Loop` meets neither of
//~ ERROR R-Bound @31
// A-exec-held-captures-own-cap-strict's neighbour: the capture's portability has no bound component (an `affine` type), so R-Spawn's failure falls to the dispatch (`local`) and R-Migrate's hold of the `held` argument to the migration (`any`; decision 1401).
effect Exec {
    tail op spawn(f: held fn() -> Unit) -> Unit;
    once op pause() -> Unit;
}
handler Loop(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    once pause() cont k { slot_push_ready(self.s, k) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
struct P: forget copy affine { v: Int }
fn go[ex: Exec]() -> Unit {
    let p = P { v: 1 };
    ex.spawn(|| -> Unit { let v = p.v; event("child") });
    event("go")
}
fn main[al: Alloc]() -> Int {
    with ex = Loop(slots[al]()) { go[ex]() };
    0
}
