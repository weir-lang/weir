// corpus.md §5.M.1 R-builtin-arity-clause ❌ W-Arity

// `push` takes a queue and a continuation; `slot_new` takes its table.
//~ ERROR W-Arity @7
//~ ERROR W-Arity @9
//~ UNCHECKED ill-formed
handler H for Io { once readable() cont k { push(k); resume k(()) } }
handler N(s: Slots[Unit, once]) for Tasks shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)); let w = slot_new(); () }
    finally { slot_drop(self.s) }
}
effect Tasks { tail op spawn(f: held fn() -> Unit) -> Unit; }
fn main[al: Alloc]() -> Unit {
    with h = H { h.readable() };
    with s = N(slots[al]()) { s.spawn(|| -> Unit { () }) }
}
