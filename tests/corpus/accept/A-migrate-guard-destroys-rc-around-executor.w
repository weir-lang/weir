// corpus.md §5.K.207 A-migrate-guard-destroys-rc-around-executor ✅ R-Migrate: a guard around the `with` of an executor destroys an `Rc`: the cell is the installer's, and no suspension of a task or of the body holds it
// The guard runs where the `with` was entered. Value 4.
//~ OUTCOME value 4
effect Exec { once op pause() -> Unit; tail op spawn(f: held fn() -> Unit) -> Unit; }
handler W[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    once pause() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } }
        };
        slot_drop(self.s)
    }
}
fn main[al: Alloc, th: Threads]() -> Int {
    let v = rc[al](4);
    with ex = W[th](slots[al]()) { ex.spawn(|| -> Unit { ex.pause() }) } on_abort { destroy v };
    let n = *v;
    destroy v;
    n
}
