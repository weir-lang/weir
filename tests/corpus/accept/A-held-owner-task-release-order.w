// corpus.md §5.R.2 A-held-owner-task-release-order ✅ R-Held clause 9, R-Owner clause 13: what a task's `move(…)` list moved in goes back the last listed first, where the task ends, where it is cancelled before it starts, and where a later argument aborts
// The body names the owners in another order than the list does, which decides nothing.
//~ OUTCOME value 1
//~ TRACE spawned, runs, p, r, q, spawned, p, r, q, p, r, q, caught
struct Q: forget copy { x: Int }
struct Op: forget { a: Arena, n: Int }
fn mk[b: Alloc]() -> Arena { let a = arena[b](); let r = alloc_ref(a, Q { x: 1 }); a }
effect Ex { raise op boom() -> !; }
handler Catch for Ex { raise boom() { event("caught"); () } }
effect Exec { tail op spawn(f: held fn() -> Unit, n: Int) -> Unit; }
handler Pool(s: Slots[Unit, once], run: Bool) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit, n: Int) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                if self.run { resume k(()) } else { cancel k };
                slot_done(self.s)
            } else { break }
        };
        slot_drop(self.s)
    }
}
handler Sh[up: Alloc portable](n: Str) for Alloc shared region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { event(self.n); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn arg[c: Ex](late: Bool) -> Int { if late { c.boom() } else { 1 } }
fn go[al: Alloc](run: Bool, late: Bool) -> Unit {
    with p = Sh[al]("p") { with q = Sh[al]("q") { with r = Sh[al]("r") { with ex = Pool(slots[al](), run) { with c = Catch {
        let a = Op { a: mk[p](), n: 3 };
        let b = Op { a: mk[q](), n: 3 };
        let d = Op { a: mk[r](), n: 3 };
        ex.spawn(move(b, d, a) || -> Unit { event("runs"); let n = a.n +% d.n +% b.n; () }, arg[c](late));
        event("spawned")
    } } } } }
}
fn main[al: Alloc]() -> Int { go[al](true, false); go[al](false, false); go[al](false, true); 1 }
