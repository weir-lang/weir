// corpus.md §5.W.9 R-slice-overlap-spawn ❌ R-Loan, R-Spawn: two `&mut` views sharing element 1 handed to two tasks
// Ranges `0..2` and `1..3` meet, so the second task would write what the first may: R-Loan at each hand-over, and R-Spawn at the second, whose capture `hi` writes what the first task's `lo` reaches on another thread (data-race monitor, which the `Nursery` children, on one thread, never met).
//~ ERROR R-Loan @42
//~ ERROR R-Loan @43
//~ ERROR R-Spawn @43
//~ UNCHECKED violation data-race
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_mut as buf_slice_mut};
use std::slice::{replace_at as slice_replace};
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
fn main[th: Threads, a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](3usize);
    buf_push<Int>[a](&mut v, 0);
    buf_push<Int>[a](&mut v, 0);
    buf_push<Int>[a](&mut v, 0);
    if 3usize <= v.len {
        let lo = buf_slice_mut<Int>(&mut v, 0usize, 2usize);
        let hi = buf_slice_mut<Int>(&mut v, 1usize, 3usize);
        with t = Exec[th](slots[a]()) {
            t.spawn(|| -> Unit { if 1usize < lo.len { let o = slice_replace<Int>(&mut *lo, 1usize, 1); () } else { () } });
            t.spawn(|| -> Unit { if 0usize < hi.len { let o = slice_replace<Int>(&mut *hi, 0usize, 2); () } else { () } })
        }
    } else { () };
    destroy[f] v;
    0
}
