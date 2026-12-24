// corpus.md §5.K.4 A-held-owner-task-argument-aborts ✅ R-Held: an argument after a task literal aborts: the literal never becomes a task, and what it moved is released there
// The abort released the arena at a point the check named no release at (decision 15985): a pending literal holds what its `move(…)` list moved.
//~ OUTCOME value 1
//~ TRACE free, caught
struct Q: forget copy { x: Int }
struct Op: forget { a: Arena, n: Int }
fn mk[b: Alloc]() -> Arena { let a = arena[b](); let r = alloc_ref(a, Q { x: 1 }); a }
effect Ex { raise op boom() -> !; }
handler Catch for Ex { raise boom() { event("caught"); () } }
effect Exec { tail op spawn(f: held fn() -> Unit, n: Int) -> Unit; }
handler Pool(s: Slots[Unit, once], run: Bool) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit, n: Int) { slot_push_ready(self.s, task(f)) }
    finally {
        loop { if slot_next(self.s) { let k = slot_take(self.s); if self.run { resume k(()) } else { cancel k }; slot_done(self.s) } else { break } };
        slot_drop(self.s)
    }
}
handler Sh[up: Alloc portable](n: Str) for Alloc shared region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { event(self.n); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn main[al: Alloc]() -> Int { with u = Sh[al]("free") { with ex = Pool(slots[al](), true) { with c = Catch {
    let o = Op { a: mk[u](), n: 3 };
    ex.spawn(move(o) || -> Unit { event("runs"); let n = o.n; () }, if coin() { 1 } else { c.boom() });
    ()
} }; 1 } }
