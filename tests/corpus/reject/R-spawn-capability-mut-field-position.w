// corpus.md §5.S.1 R-spawn-capability-mut-field-position ❌ R-Spawn: a supplied capability's op takes a struct holding an `&mut Option<&Node>`, through which its clause hands the callee a view into the region the callee writes
// An op parameter whose type holds an `&mut` is a position through which the instance hands values: the instance's state reaches arena `a`, which `q` is too (R-Spawn clause 15). Unchecked: violation data-race.
//~ ERROR R-Spawn @48
//~ UNCHECKED violation data-race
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
struct Node: forget copy { v: Int }
struct Two<A, B>: forget { a: A, b: B }
effect Fill { tail op fill(o: Two<&mut Option<&Node>, Int>) -> Unit; }
handler S(v: &Node) for Fill shared {
    tail fill(o: Two<&mut Option<&Node>, Int>) { *o.a = Some<&Node>(self.v) }
}
fn rw<q: region>[f: Fill, th: Threads, al: Alloc](y: Ref[q] Node) -> Unit {
    let slot = None<&Node>();
    f.fill(Two<&mut Option<&Node>, Int> { a: &mut slot, b: 0 });
    let c = slot;
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let k = match c { Some(n) => (*n).v, None => 0 }; () });
        t.yield_now();
        y.v = 9
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with s = S(&*y) { rw[s, th, al](y) };
    y.v
}
