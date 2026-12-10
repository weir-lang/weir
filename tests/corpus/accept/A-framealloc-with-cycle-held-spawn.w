// corpus.md §5.K.26 A-framealloc-with-cycle-held-spawn ✅ a `with`-bound `spawn` of a closure that calls its own unit is no frame edge: the unit suspends through a cap parameter, yet takes no `Alloc` (value 7)
// The task calls `run` with its own executor, whose `tick` it suspends on: a task suspends on no handler outside it but its executor (R-Held clause 8; decision 12940, where `run` took a separate `Tick`).
//~ OUTCOME value 7
effect Net { tail op spawn(f: held fn() -> Unit) -> Unit; once op tick() -> Unit; }
handler Pool(n: Atomic[Int]) for Net shared {
    tail spawn(f: fn() -> Unit) { let i = fetch_add(&self.n, 1, SeqCst); () }
    once tick() cont k { resume k(()) }
}
fn run[t: Net](i: Int) -> Unit {
    t.tick();
    if i > 0 { with ex = Pool(atomic(0)) { ex.spawn(|| -> Unit { run[ex](i -% 1) }); () } } else { () }
}
fn main() -> Int { with t = Pool(atomic(0)) { run[t](2); () }; 7 }
