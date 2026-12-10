// corpus.md §5.J R-alias-supply-slots-backing-capture ❌ R-BoundSupply: R-alias-supply-slots-backing-root with the executor captured by a closure passed to the limited function
// A closure carries the capabilities it captures (R-BoundSupply clause 2): `ex`'s clause row holds its table's backing, the root `Alloc` (decision 5140). Unchecked, `task` takes the frame inside `g`: effect-row.
//~ ERROR R-BoundSupply @15
//~ UNCHECKED violation effect-row
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Drain(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } };
        slot_drop(self.s)
    }
}
limit soft = names only {Exec, Alloc} ground {diverge};
fn g(f: fn() -> Unit) -> Unit within soft { f() }
fn main[al: Alloc]() -> Int { with ex = Drain(slots[al]()) { g(|| -> Unit { ex.spawn(|| -> Unit { () }) }) }; 1 }
