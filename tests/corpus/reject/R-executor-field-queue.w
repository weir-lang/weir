// corpus.md §5.K.18 R-executor-field-queue ❌ W-Type

// `P(queue())` for a `Slots[Unit, once]` field: a queue is not a continuation table. Unchecked, ill-formed. (executor mutation pass; kills `expect_ty`'s `NewSlots` `&&` → `||`)
//~ ERROR W-Type @15
//~ UNCHECKED ill-formed
effect Ex { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler P(s: Slots[Unit, once]) for Ex shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } };
        slot_drop(self.s)
    }
}
fn main() -> Int {
    with ex = P(queue()) { ex.spawn(|| -> Unit { event("t") }); () };
    0
}
