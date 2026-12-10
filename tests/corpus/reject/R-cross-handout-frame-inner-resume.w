// corpus.md §5.R.1 R-cross-handout-frame-inner-resume ❌ R-Escape: R-cross-handout-frame-write with the task's suspension inside an inner handler's `resume`, and its read after that `resume` returns; unchecked, a data race
// Decision 2680. The second worker knows nothing of the clause after the hand-out, so it runs the task on a new strand of it; the frames the task carries go with it: `Twice`'s `resume j(())`, made on the task's old strand, returns on the new one, so `r.v` after the inner `with` races with the clause's `b.v = 7` (path 12). Returning to the old strand, which the clause goes on running on, would put the read after the write.
//~ ERROR R-Escape @10
//~ UNCHECKED violation data-race
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; once op yield(b: &mut B) -> Unit; }
effect Step { once op step() -> Unit; }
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
handler Twice[al: Alloc]() for Step { once step() cont j { resume j(()); () } }
fn main[th: Threads, al: Alloc]() -> Int {
    let y = B { v: 0 };
    with ex = Pool[th](slots[al]()) {
        let r = &mut y;
        ex.spawn(|| -> Unit {
            with st = Twice[al]() { st.step(); ex.yield(r) };
            let w = r.v;
            ()
        });
        ()
    };
    y.v
}
