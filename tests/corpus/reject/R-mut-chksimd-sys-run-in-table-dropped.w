// corpus.md §5.K.194 R-mut-chksimd-sys-run-in-table-dropped ❌ W-Move: `sys_run_in[sy](self.s, op_timeout(…))` in `finally` whose op operand drops the table `self.s`; unchecked, the run reads the moved table (decision 3887)
// Decision 3887's audit: `sys_run_in` reads its table first, as the slot built-ins do; one its op's operand moved is a use of a moved value.
//~ ERROR W-Move @13
//~ UNCHECKED violation object-liveness
effect Exec {
    tail op waker() -> Waker;
    tail op wake(w: Waker) -> Unit;
}
handler Seq[sy: Sys](s: Slots[Unit, once]) for Exec shared {
    tail waker() { slot_new(self.s) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    finally {
        let r = sys_run_in[sy](self.s, op_timeout({ slot_drop(self.s); 1 }));
        ()
    }
}
fn main[sy: Sys, al: Alloc]() -> Int {
    with ex = Seq[sy](slots[al]()) { let w = ex.waker(); ex.wake(w) };
    0
}
