// corpus.md §5.K.4 A-held-move-borrow-of-owner-exclusive-backing ✅ R-Held clause 9: a struct borrowing an arena over an exclusive backing moves into a task that may run on another thread: what starts or cancels the task releases no owner, so it runs no backing there
// R-held-owner-task-backing's neighbour, whose struct holds the arena itself: the release where the task starts is of the owners its `move(…)` list still holds there, never of what else it moved.
//~ OUTCOME value 1
//~ TRACE runs
handler Bk[up: Alloc](n: Str) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { event(self.n); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Pool(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } };
        slot_drop(self.s)
    }
}
struct L: forget { r: &Arena, n: Int }
fn main[al: Alloc]() -> Int { with b = Bk[al]("free") {
    let a = arena[b]();
    with ex = Pool(slots[al]()) {
        let l = L { r: &a, n: 3 };
        ex.spawn(move(l) || -> Unit { event("runs"); let n = l.n; () })
    };
    1
} }
