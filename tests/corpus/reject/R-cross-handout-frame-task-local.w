// corpus.md §5.R.1 R-cross-handout-frame-task-local ❌ R-Escape: R-cross-handout-frame-write with the referent the task's own local: the clause writes it after another worker may have resumed the task and ended its scope; unchecked, a cont-capture violation
// Decision 2601 (hole, found by mutation in decision 2600's pass): the same frame, ended by the task's own run rather than raced: on the path where the second worker takes `k` and runs the task to its end, `b.v = 7` writes `t` after its block ended. The task reads nothing of `t` after `yield`: a read there races with the clause's write first (path 12, decision 2680), which R-cross-handout-frame-write pins.
//~ ERROR R-Escape @9
//~ UNCHECKED violation cont-capture
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; once op yield(b: &mut B) -> Unit; }
struct B: forget { v: Int }
handler Pool[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    once yield(b: &mut B) cont k { slot_push_ready(self.s, k); b.v = 7 }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
            }
        };
        slot_drop(self.s)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    with ex = Pool[th](slots[al]()) {
        ex.spawn(|| -> Unit { let t = B { v: 0 }; ex.yield(&mut t); () });
        ()
    };
    0
}
