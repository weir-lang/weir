// corpus.md §5.O.8 R-spawn-child-guard-token ❌ R-Spawn

// Decision 291: a task whose `on_abort` block frees a box through the exclusive `fr`, resolved lexically. The guard's capabilities are the guarded expression's, so the task captures `fr`, and the cleanup runs on the task's thread when the throw, caught inside the task, aborts the guarded block (migration monitor). A throw past the task itself is R-Held (R-spawn-child-throw-outside).
//~ ERROR R-Spawn @36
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
struct P: forget { x: Int }
handler MyFree[b: Free](tag: Int) for Free region b { tail free(p: Mem[_]) { event("free"); b.free(p) } }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[th: Threads, a: Alloc, f: Free]() -> Int {
    with fr = MyFree[f](0) {
        with x = Exec[th](slots[a]()) {
            x.spawn(|| -> Unit {
                with t = Catch { { if coin() { t.throw("x") } else { () } } on_abort { let q = new[a] P { x: 1 }; destroy q } }
            });
            ()
        };
        1
    }
}
