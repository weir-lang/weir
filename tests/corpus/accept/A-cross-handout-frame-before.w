// corpus.md §5.R.1 A-cross-handout-frame-before ✅ R-cross-handout-frame-write's neighbour: the clause writes through its `&mut` parameter before it hands `k` to the table, and a second op parks its continuation and wakes it after reading its own: the task's run after the hand-out sees both
// Decision 2601: the frame is the clause's until `slot_push_ready` or `slot_park` stores the continuation, so what it does before is ordered before the task resumes on either worker (value 70 on every path).
//~ OUTCOME value 70
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; once op yield(b: &mut B) -> Unit; once op nap(b: &B) -> Unit; }
struct B: forget { v: Int }
handler Pool[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    once yield(b: &mut B) cont k { b.v = b.v +% 7; slot_push_ready(self.s, k) }
    once nap(b: &B) cont k { let w = slot_new(self.s); let x = b.v; slot_park(self.s, w, k); let n = slot_wake(self.s, w); () }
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
    let y = B { v: 0 };
    with ex = Pool[th](slots[al]()) {
        let r = &mut y;
        ex.spawn(|| -> Unit { let q = B { v: 3 }; ex.nap(&q); ex.yield(r); r.v = r.v *% 10; () });
        ()
    };
    y.v
}
