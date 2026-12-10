// corpus.md §5.R.1 R-cross-body-reads-after-worker-acquires ❌ R-Spawn: a task of a one-worker `cross` executor writes `b` through a captured `&mut` and yields; the `with` body, which yields twice, then reads `b`; unchecked, the read races even though the worker resumed the task's continuation first (decision 2600)
// Decision 2600 (kills `enter_cont`'s guard `taken` mutated to `false` and `Run::task`'s `!=` mutated to `==`, decision 2550). On the one path the task writes `b.v` and yields, the body yields again, and the worker hands out the task's continuation, acquiring the clock its readying released, which knows the write; then it runs the body once more, which reads `b.v`. The body's continuation is a task too: its strand, made at its first hand-out, acquires only its own clock, so the read races (R-Spawn clause 19 rejects it statically). With the first mutant the body's continuation, carrying no strand, runs on the worker's; with the second every continuation captured outside a task carries its worker's strand, so the body runs on `main`'s: either way the read is ordered after the write and the run ends in value 9.
//~ ERROR R-Spawn @31
//~ UNCHECKED violation data-race
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; once op yield() -> Unit; }
handler Solo(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    once yield() cont k { slot_push_ready(self.s, k) }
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
struct B: forget { v: Int }
fn main[al: Alloc]() -> Int {
    let b = B { v: 5 };
    let c = B { v: 0 };
    with ex = Solo(slots[al]()) {
        let r = &mut b;
        ex.spawn(|| -> Unit { r.v = 9; ex.yield() });
        ex.yield();
        ex.yield();
        c.v = b.v
    };
    c.v
}
