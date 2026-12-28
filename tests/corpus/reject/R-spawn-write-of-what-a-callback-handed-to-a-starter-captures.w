// corpus.md §5.S.2 R-spawn-write-of-what-a-callback-handed-to-a-starter-captures ❌ R-Spawn: `start` runs its callback in a task, and the caller writes the `n` that the callback reads
//~ ERROR R-Spawn @17
//~ UNCHECKED violation data-race
effect Tasks { once op yield_now() -> Unit; tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 { loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } } };
        slot_drop(self.s)
    }
}
struct N: forget { v: Int }
fn start[t: Tasks portable migrates cross inside(f)](f: fn() -> Unit portable) -> Unit { t.spawn(|| -> Unit { f() }) }
fn main[th: Threads, al: Alloc]() -> Int {
    let n = N { v: 0 };
    with t = Exec[th](slots[al]()) { start[t](|| -> Unit { let k = n.v; () }); t.yield_now(); n.v = 2 };
    n.v
}
