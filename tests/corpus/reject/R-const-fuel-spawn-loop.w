// corpus.md §5.W.16 R-const-fuel-spawn-loop ❌ R-Comptime

// Each iteration of the initialiser's `loop` hands a task to a one-worker executor (the compile-time root supplies no `Threads`); each task runs on a strand of its own (decision 2550), whose data-race clock copies an entry per strand so far. A fork pays a fuel per strand so far, so the evaluation exhausts the compile-time fuel, as `loop {}` does (R-const-fuel); unpaid, the clocks grew with the square of the iterations until the machine's memory ran out (a mutant of R-const-fuel, decision 516). Static only.
//~ ERROR R-Comptime @21
effect Tasks { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Solo(s: Slots[Unit, once]) for Tasks shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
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
const N: Int = loop {
    with t = Solo(slots[Alloc]()) {
        t.spawn(|| -> Unit {});
        ()
    };
};
fn main() -> Int { N }
