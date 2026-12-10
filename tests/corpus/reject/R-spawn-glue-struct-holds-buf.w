// corpus.md §5.S.1 R-spawn-glue-struct-holds-buf ❌ R-Spawn
// R-spawn-glue-buf-element-ref with the `Buf<W[a]>` moved into a field of `HB` first: destroying `h` runs the buffer's glue, which runs each element's, writing `self.n.v` in region `a` beside a task reading `r.v`, the executor's body having suspended on the executor. A drop row joins the region storage its fields' glue writes, raw storage included (decision 10270). The guard of the suspension destroys `h` too.
//~ ERROR R-Spawn @42
//~ ERROR R-Spawn @43
//~ UNCHECKED violation data-race
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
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
struct W: destruct { n: Ref[home] Node } drop { self.n.v = 5; }
struct HB<T>: destruct { b: Buf<T> }
fn main[th: Threads, al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    let v = buf_with_capacity<W[a]>[al](1usize);
    buf_push<W[a]>[al](&mut v, W { n: r });
    let h = HB<W[a]> { b: v };
    with n = Exec[th](slots[al]()) {
        n.spawn(|| -> Unit { let x = r.v; () });
        n.yield_now() on_abort { destroy[fr] h };
        destroy[fr] h
    };
    r.v
}
