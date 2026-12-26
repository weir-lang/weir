// corpus.md §5.K.208 R-spawn-reads-what-a-closure-writes-past-a-loop ❌ R-Spawn: the task reads `b.v`, and `w`, called after a loop that may take no turn, writes it while the task may run
// Found by breaking the self-hosted check: with a mutant of `Trace::forgets` (origin.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Spawn @18
//~ ERROR R-Spawn @22
//~ UNCHECKED inconclusive fuel
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally { par[th] i in 0..2 { loop {} }; }
}
struct B: forget { v: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let b = B { v: 0 };
    let w = || -> Unit { b.v = 1 };
    with m = Exec[th](slots[al]()) {
        m.spawn(|| -> Unit { let y = b.v; });
        for i in 0..2 {};
        w()
    };
    0
}
