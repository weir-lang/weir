// corpus.md §5.K.17 R-spawn-task-in-a-loop-writes-what-it-was-lent ❌ R-Spawn: a `loop` spawns a task that writes past an `&mut`, twice (decision 16993)
//~ ERROR R-Spawn @21
//~ UNCHECKED violation data-race
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) } tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) } finally {
        par[th] i in 0..2 { loop { if slot_next(self.s) {
            let k = slot_take(self.s);
            resume k(());
            slot_done(self.s)
        } else { break } } };
        slot_drop(self.s)
    }
}
struct S: forget { v: Int }
fn go[t: Tasks portable forget quiet inside(p)](p: &mut Int) -> Unit {
    loop {
        t.spawn(|| -> Unit { *p = 1 });
        if coin() { break } else { () };
    };
    ()
}
fn main[th: Threads, al: Alloc]() -> Int {
    let c = S { v: 0 };
    with t = Exec[th](slots[al]()) {
        go[t](&mut c.v);
        ()
    };
    c.v
}
