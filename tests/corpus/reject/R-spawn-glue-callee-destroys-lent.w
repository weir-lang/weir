// corpus.md §5.S.1 R-spawn-glue-callee-destroys-lent ❌ R-Spawn
// `Buf::clear` destroys the elements behind its `&mut` parameter at its type parameter, out of its own sight, beside a task, the executor's body having suspended on the executor: the elements' glue writes `x.v` through the `&mut` each holds (the first `buf_clear`), and region `a` through the `Ref` each holds (the second). The call writes both, as a destruction of those values does (decision 10270).
//~ ERROR R-Spawn @44
//~ ERROR R-Spawn @51
//~ UNCHECKED violation data-race
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::clear as buf_clear};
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
struct S: forget { v: Int }
struct Node: forget copy { v: Int }
struct M: destruct { m: &mut Int } drop { *self.m = 5; }
struct R: destruct { n: Ref[home] Node } drop { self.n.v = 5; }
fn main[th: Threads, al: Alloc, fr: Free]() -> Int {
    let x = S { v: 1 };
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    let b = buf_with_capacity<M>[al](1usize);
    buf_push<M>[al](&mut b, M { m: &mut x.v });
    with n = Exec[th](slots[al]()) {
        n.spawn(|| -> Unit { let z = x.v; () });
        n.yield_now();
        buf_clear<M>[fr](&mut b)
    };
    let c = buf_with_capacity<R[a]>[al](1usize);
    buf_push<R[a]>[al](&mut c, R { n: r });
    with n = Exec[th](slots[al]()) {
        n.spawn(|| -> Unit { let z = r.v; () });
        n.yield_now();
        buf_clear<R[a]>[fr](&mut c)
    };
    destroy[fr] b;
    destroy[fr] c;
    x.v +% r.v
}
