// corpus.md §5.S.1 R-spawn-glue-buf-element-ref ❌ R-Spawn
// Destroying a `Buf<W[a]>` runs each element's glue, which writes `self.n.v` in region `a` through a `Ref`, beside a task reading `r.v`, the executor's body having suspended on the executor: the drop row of a struct whose glue destroys its type arguments from raw storage names the region storage their glue writes (decision 10270). The push, after the suspension, is reported too: its summary writes what an element's glue may write.
//~ ERROR R-Spawn @41
//~ ERROR R-Spawn @42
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
fn main[th: Threads, al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    let k = 2;
    with n = Exec[th](slots[al]()) {
        n.spawn(|| -> Unit { let x = r.v; () });
        n.yield_now();
        let v = buf_with_capacity<W[a]>[al](1usize);
        buf_push<W[a]>[al](&mut v, W { n: r });
        destroy[fr] v
    };
    r.v
}
