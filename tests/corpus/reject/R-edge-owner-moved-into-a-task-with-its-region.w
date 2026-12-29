// corpus.md §5.K.208 R-edge-owner-moved-into-a-task-with-its-region ❌ R-Edge: the task takes the tracked region `r` by `move(r)` with no guard: a task cancelled before it starts drops nothing, so `r` is never released
// Found by breaking the self-hosted check: with a mutant of `ran` (moves.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Edge @22
//~ UNCHECKED violation explicit-drop
struct P: forget copy { x: Int }
effect Park { once op wait() -> Unit; }
effect Keep { tail op poke() -> Int; }
effect Take { tail op take(o: Tracked) -> Unit; }
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Pl(s: Slots[Unit, once], run: Bool) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop { if slot_next(self.s) { let k = slot_take(self.s); if self.run { resume k(()) } else { cancel k }; slot_done(self.s) } else { break } };
        slot_drop(self.s)
    }
}
fn work[a: Alloc](n: Int) -> Int { let b = new[a] P { x: n }; let v = (*b).x; destroy[a] b; v }
fn eat(o: Tracked) -> Unit { destroy o }
fn same(o: Tracked) -> Tracked { o }
fn run(f: fn() -> Int) -> Int { f() }
fn boom[t: Throw]() -> Int { t.throw("m") }
fn main[al: Alloc]() -> Int { let c = true;  let r = tracked_arena[al](); with r { with e = Pl(slots[al](), false) { e.spawn(move(r) || -> Unit { let u = work[r.alloc](2); destroy r }); event("made") }; (); (); 1 } }
