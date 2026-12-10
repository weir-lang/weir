// corpus.md §5.H.3 R-cont-escape ❌ R-ContCapture (`O_inst ∋ origin(x)`, while `q` outlives `x`); Core W reports R-ContCapture

// --- shared setup ---
effect Park { once op park() -> Unit; }
// --- case ---
// Core W reports R-ContCapture: the clause pushes `k` into a queue reached through a borrow, which it does not own (decision 145). O_inst ∋ origin(x), and `q` outlives `x` (R-ContCapture). M0 enforces it with continuation owners: `q` is reached through a borrow, so it is foreign (R-ContCapture clause 2).
//~ ERROR R-ContCapture @10
//~ ERROR R-ContCapture @18
//~ UNCHECKED violation cont-capture
handler Parker(mut q: &mut Queue[Unit, once]) for Park { once park() cont k { push(self.q, k) } }
fn main() -> Unit {
    let q: Queue[Unit, once] = queue();
    {
        let x = 5;
        with h = Parker(&mut q) { let r = &x; h.park(); let y = *r; () }
    };
    let k = pop(q);
    resume k(());
    drop_empty(q)
}
//| let mut q: LinearQueue<Cont<(), ()>> = LinearQueue::new();
//| {
//|     let x = 5;
//|     with h = parker(&mut q) {                              // clause: q.push(k); return
//|         let r = &x;  park();  print(*r);
//|     }
//| }
//| q.pop().resume(());
