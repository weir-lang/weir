// corpus.md §5.K.4 R-held-owner-task-backing ❌ R-Spawn: a struct holding an arena over an exclusive backing moves into a task that may run on another thread, whose drop of it runs the backing there
// As a bare arena's (decisions 15980, 15985). Over a `portable` backing it is accepted (A-held-owner-task-moved). Static only.
//~ ERROR R-Spawn @22
struct Q: forget copy { x: Int }
struct Op: forget { a: Arena, n: Int }
handler Bk[up: Alloc](n: Str) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { event(self.n); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn mk[b: Alloc]() -> Arena { let a = arena[b](); let r = alloc_ref(a, Q { x: 1 }); a }
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Pool(s: Slots[Unit, once], run: Bool) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop { if slot_next(self.s) { let k = slot_take(self.s); if self.run { resume k(()) } else { cancel k }; slot_done(self.s) } else { break } };
        slot_drop(self.s)
    }
}
fn main[al: Alloc]() -> Int { with b = Bk[al]("free") { with ex = Pool(slots[al](), true) {
    let o = Op { a: mk[b](), n: 3 };
    ex.spawn(move(o) || -> Unit { event("runs"); let n = o.n; () });
    ()
}; 1 } }
