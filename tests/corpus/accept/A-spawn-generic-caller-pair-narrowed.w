// corpus.md §5.S.1 A-spawn-generic-caller-pair-narrowed ✅ R-Spawn: A-spawn-handle-payload-other-instance from generic code: `&w.a` of type `&Two<T, Int>`, `T` an `owned` type parameter of the caller, out of a local also holding a handle to a `Two<Int, Bool>` in the arena written (value 12)
// The position, instantiated at the caller's own `T`, names only `owned` type parameters of the caller, so its pointee `Two<T, Int>` decides the pairing: an `Int` field is no `Bool` one, so the handle's region is not handed there (R-Spawn clause 15).
//~ OUTCOME value 12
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
fn rw<q: region, T: copy portable owned>[th: Threads, al: Alloc](y: Ref[q] Node, p: &Two<T, Int>) -> Unit {
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let k = (*p).b; () });
        t.yield_now();
        y.v = 9
    }
}
fn mid<r: region, T: copy portable owned>[th: Threads, al: Alloc](y: Ref[r] Node, z: Ref[r] Two<Int, Bool>, v: T) -> Int {
    let w = Two<Two<T, Int>, Ref[r] Two<Int, Bool>> { a: Two<T, Int> { a: v, b: 3 }, b: z };
    rw<T>[th, al](y, &w.a);
    w.a.b
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let z = alloc_ref(a, Two<Int, Bool> { a: 2, b: true });
    let n = mid<Bool>[th, al](y, z, false);
    y.v +% n
}
