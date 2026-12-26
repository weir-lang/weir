// corpus.md §5.K.207 R-bound-shared-parameter-held-as-the-task-moves ❌ R-Bound: `s` holds `e` as its task may move, which needs a `portable` token; `shared` says nothing of that (R-SharedState clause 7), and the `Sh` that `main` supplies writes its state plainly
// Found among generated programs, beside the self-hosted check, which accepted it.
//~ ERROR R-Bound @14
//~ UNCHECKED outcome
effect Tasks { once op yield_now() -> Unit; tail op spawn(f: held fn() -> Unit) -> Unit; }
handler X(s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally { loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } }; slot_drop(self.s) }
}
effect Sh { tail op ping() -> Unit; }
handler P(mut n: Int) for Sh shared { tail ping() { self.n = 1 } }
fn s[e: Sh shared, al: Alloc {alloc: tail} portable]() -> Unit { with n = X(slots[al]()) { n.yield_now(); e.ping() } }
fn main[al: Alloc {alloc: tail} portable]() -> Int { with h = P(0) { s[h, al]() }; 0 }
