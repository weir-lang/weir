// corpus.md §5.R.4 R-sharedstate-mutex-buf-ref-handle ❌ R-Spawn: the `Ref[r]` handles a `Buf` behind a `Mutex` holds still make `H`'s token non-portable
//~ ERROR R-Spawn @49
//~ ERROR R-Spawn @50
// A-sharedstate-mutex-buf-cross's neighbour and R-region-write-shared-handler's: a `Buf`'s own storage is no handle (decision 1330), but its type argument `Ref[r] Node` is one, which `bump` copies out of the lock and writes through in `poke` on two tasks' threads. Data-race monitor.
//~ UNCHECKED violation data-race
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref_checked as buf_ref_checked};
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
fn poke<q: region>(r: Ref[q] Node) -> Unit { r.v = 5 }
effect E { tail op bump() -> Unit; }
handler H<r: region, s: region>[lk: Lock, p: Panic, f: Free[s]](b: Mutex[Buf<Ref[r] Node>[s]]) for E shared {
    tail bump() {
        let n = lk.with_lock(&self.b, |v: &mut Buf<Ref[r] Node>[s]| -> Ref[r] Node { let x = buf_ref_checked<Ref[r] Node>[p](&*v, 0usize); *x });
        poke(n)
    }
    finally { let b = self.b; destroy[f] b }
}
fn main[th: Threads, al: Alloc, lk: Lock, p: Panic, f: Free]() -> Int {
    let a = arena[al]();
    let n = alloc_ref(a, Node { v: 1 });
    let v = buf_with_capacity<Ref[a] Node>[al](0usize);
    buf_push<Ref[a] Node>[al](&mut v, n);
    let m = mutex(v);
    with e = H[lk, p, f](m) {
        with t = Exec[th](slots[al]()) {
            t.spawn(|| -> Unit { e.bump() });
            t.spawn(|| -> Unit { e.bump() })
        }
    };
    n.v
}
