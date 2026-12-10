// corpus.md §5.K.72 R-spawn-repointed-boxed-capture-shared ❌ R-ShapeStable, R-Spawn, W-Type: a task matches `&mut *q.o` and writes `c.slot` through its handle, where `main` re-pointed `q.o`, a field of a boxed struct, after the hand-over
// `q: Box[heap] Q` may be re-pointed to a place holding a shape only through the box and `Q`'s `o` field (W-ClosureBorrow clause 6, R-ShapeStable clause 1; kills the `Ty::Boxed` and `Ty::Named` arms of `Index::repoints_to_place_in`). Ported to tasks of a two-worker `cross` executor (decision 13251): the holder is no `copy` struct, so a `held` literal captures it by reference (R-Held clause 5) and sees the re-point, unlike an `&mut` local, which it captures by value (R-Held clause 4). Unchecked: violation shape.
//~ ERROR R-Spawn @41
//~ ERROR R-ShapeStable @43
//~ ERROR R-Spawn @47
//~ ERROR W-Type @47
//~ UNCHECKED violation shape
// --- shared setup ---
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else {
                    break
                }
            }
        };
        slot_drop(self.s)
    }
}
// --- case ---
enum Opt: forget copy { Full(Int), Empty }
struct Cell: forget copy { slot: Opt }
struct Q: forget { o: &mut Opt }
fn main[th: Threads, al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    let c = alloc_ref(a, Cell { slot: Full(4) });
    let l = Full(1);
    let q = new[al] Q { o: &mut l };
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit {
            match &mut *q.o {
                Full(p) => { c.slot = Empty; *p = 1; () },
                Empty => (),
            }
        });
        q.o = &mut c.slot;
        ()
    };
    destroy[fr] q;
    0
}
