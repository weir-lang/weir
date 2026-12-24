// corpus.md §5.K.4 A-held-owner-task-moved ✅ R-Held: an arena in a struct, moved into a task, is the task's: released once, where its body drops it or, cancelled before it starts, by the cancel
// Native code left the moved value in its maker's local, whose scope's end released it before the task ran, and again in the task: a double free (decision 15985). A `Mutex` of one is moved alike.
//~ OUTCOME value 1
//~ TRACE made, reads, free, mutex, free, free, destroyed, cancelled, made, free, free, free
struct Q: forget copy { x: Int }
struct Op: forget { a: Arena, n: Int }
fn mk[b: Alloc]() -> Arena { let a = arena[b](); let r = alloc_ref(a, Q { x: 1 }); a }
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Pool(s: Slots[Unit, once], run: Bool) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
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
fn fill[u: Alloc portable, al: Alloc portable](run: Bool) -> Unit { with ex = Pool(slots[al](), run) {
    let o = Op { a: mk[u](), n: 3 };
    let m = mutex(mk[u]());
    let r = Op { a: mk[u](), n: 4 };
    ex.spawn(move(o) || -> Unit { event("reads"); let n = o.n; () });
    ex.spawn(move(m) || -> Unit { event("mutex"); let k = m; () });
    ex.spawn(move(r) || -> Unit { destroy r; event("destroyed") });
    event("made")
} }
fn main[al: Alloc]() -> Int { with u = Sh[al]("free") { fill[u, al](true); event("cancelled"); fill[u, al](false); 1 } }
