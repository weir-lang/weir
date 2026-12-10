// corpus.md §5.K.194 R-mut-chksimd-slot-table-dropped-by-operand ❌ W-Move: `slot_wake(self.s, …)` in `finally` whose waker operand drops the table `self.s`; unchecked, the wake reads the moved table (decision 3887)
// Decision 3887's audit: a slot built-in read its table `self.f` before its later operands and never again; a table an operand moved is now a use of a moved value.
//~ ERROR W-Move @16
//~ UNCHECKED violation object-liveness
effect Exec {
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
}
handler Seq(s: Slots[Unit, once]) for Exec shared {
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    finally {
        let w = slot_new(self.s);
        let b = slot_wake(self.s, { slot_drop(self.s); w });
        ()
    }
}
fn main[al: Alloc]() -> Int {
    with ex = Seq(slots[al]()) { let w = ex.waker(); ex.wake(w) };
    0
}
