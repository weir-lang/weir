// corpus.md §5.K.208 R-loan-task-of-a-finally-writes-its-state ❌ R-Loan, R-Spawn: a handler's `finally` spawns a task that writes through its state, which the executor's scope reaches too
// Found by breaking the self-hosted check: with a mutant of `instance` (handing.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Loan @13
//~ ERROR R-Spawn @13
//~ UNCHECKED outcome
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit;}
handler Pool(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } }; slot_drop(self.s) }
}
effect Poke { tail op poke() -> Int;}
handler HP[al: Alloc](mut h: &mut &mut Int) for Poke { tail poke() { 0} finally { with ex = Pool(slots[al]()) { ex.spawn(|| -> Unit { **self.h = 5;}) };} }
fn main[al: Alloc]() -> Int { let n = 0; let m = &mut n;  let v = with c = HP[al](&mut m) {}; 0}
