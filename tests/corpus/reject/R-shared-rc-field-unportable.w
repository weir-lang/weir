// corpus.md §5.K.45 R-shared-rc-field-unportable ❌ R-Spawn: a `shared` handler whose field is not portable (an `Rc`) has a token no task may capture, though it declares no `mut` field
// The token's portability is the declaration's: no `mut` field, and every field portable (`portable_state`, R-ShareCap clause 1, decision 647).
//~ ERROR R-Spawn @34
//~ UNCHECKED violation migration
// --- shared setup ---
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else {
                    break
                }
            }
        };
        slot_drop(self.s)
    }
}
// --- case ---
effect E { tail op get() -> Int; }
handler H[fr: Free[heap]](r: Rc[heap] Int) for E shared { tail get() { *self.r } finally { let d = self.r; destroy d } }
fn main[th: Threads, al: Alloc, fr: Free]() -> Int {
    let r = rc[al](1);
    with h = H[fr](r) {
        with t = Exec[th](slots[al]()) { t.spawn(|| -> Unit { let x = h.get(); }) };
        0
    }
}
