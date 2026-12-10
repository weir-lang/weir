// corpus.md §5.L.5 R-cont-resume-wrong-type ❌ W-Type

// `finally` resumes a parked `Cont[Int, once]` with `()`; the value is typed by the op that captured `k` (the interpreter computes `() + 1`; no monitor).
//~ ERROR W-Type @9
//~ UNCHECKED ill-formed
effect Get { once op get() -> Int; }
handler Later(mut q: Queue[Int, once]) for Get {
    once get() cont k { push(self.q, k) }
    finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
}
fn main() -> Unit { with g = Later(queue()) { let n = g.get(); let m = n +% 1; () } }
//| handler Later(q: Queue[Int, once]) for Get {
//|     once get() cont k { push(self.q, k) }
//|     finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
//| }
