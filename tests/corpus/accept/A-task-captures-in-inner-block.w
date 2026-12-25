// corpus.md §5.K.207 A-task-captures-in-inner-block ✅ R-Held: a task handed over in the `with` of a block captures a borrow and a number of the block, and the block then boxes its value
// Natively the frame of the `with` body lies in `main`'s: the address of the captures is read where it was written (the self-hosted optimiser read another slot). Value 12.
//~ OUTCOME value 12
effect Tasks { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler X(s: Slots[Unit, once]) for Tasks shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } };
        slot_drop(self.s)
    }
}
struct N: forget { x: Int }
fn main[al: Alloc]() -> Int {
    let sum = atomic(0);
    let b = {
        let x = 2;
        let v = atomic(7);
        with t = X(slots[al]()) { t.spawn(|| -> Unit { atomic_store(&sum, atomic_load(&v, SeqCst) +% x, SeqCst) }) };
        new[al] N { x: 3 }
    };
    let n = b.x +% atomic_load(&sum, SeqCst);
    destroy b;
    n
}
