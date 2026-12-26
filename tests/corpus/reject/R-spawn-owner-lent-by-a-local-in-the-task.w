// corpus.md §5.K.207 R-spawn-owner-lent-by-a-local-in-the-task ❌ R-Spawn: a task reads a pool through a borrow of its owner that it binds, beside a `gen_new` there
// A local that borrows an owner makes no region of its own.
//~ ERROR R-Spawn @25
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
fn main[th: Threads, al: Alloc]() -> Int {
 let p = pool[al]();
 let g = gen_new(p, 1);
 let v = 0;
 with n = Exec[th](slots[al]()) {
 n.spawn(|| -> Unit { let z = &p; let b = gen_live(z, g); () });
 n.yield_now();
 let g2 = gen_new(p, 2); ()
 };
 destroy p;
 v }
