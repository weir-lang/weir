// corpus.md §5.S.1 R-spawn-type-param-pointee-pair ❌ R-Spawn: generic code hands a writer `&w.a` of type `&T` out of a pair that also holds a handle into the region written
// A place of a type parameter's type may be any place: the handle's `Node`s may be `T`s, so its region counts at the position `&T` (R-Spawn clause 15). The argument points at `w`'s own field, never into the arena; the pairing reads only types.
//~ ERROR R-Spawn @38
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
struct Two<A, B>: forget copy { a: A, b: B }
fn rw<q: region, T: portable owned>[th: Threads, al: Alloc](y: Ref[q] Node, p: &T) -> Unit {
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let k = p; () });
        t.yield_now();
        y.v = 9
    }
}
fn mid<r: region, T: portable owned>[th: Threads, al: Alloc](y: Ref[r] Node, w: &Two<T, Ref[r] Node>) -> Unit {
    rw<T>[th, al](y, &w.a)
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let w = Two<Int, Ref[a] Node> { a: 3, b: y };
    mid<Int>[th, al](y, &w);
    y.v
}
