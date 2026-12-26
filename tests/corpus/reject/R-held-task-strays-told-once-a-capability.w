// corpus.md §5.K.207 R-held-task-strays-told-once-a-capability ❌ R-Held: a task that throws through `t` in three places, one of them its own `throw`, is told of once, at the first
// Found among generated programs, beside the self-hosted check.
//~ ERROR R-Held @15
//~ UNCHECKED violation linear
effect Tasks { once op yield_now() -> Unit; tail op spawn(f: held fn() -> Unit) -> Unit; }
handler X(s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally { loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } }; slot_drop(self.s) }
}
fn ti[t: Throw](x: Int) -> Unit { if x > 2 { t.throw("a") } else { () } }
fn main[al: Alloc, t: Throw]() -> Int {
    with n = X(slots[al]()) {
        n.spawn(|| -> Unit {
            if 1 < 2 { t.throw("e") } else { () };
            ti[t](3);
            ti[t](4)
        })
    };
    0
}
