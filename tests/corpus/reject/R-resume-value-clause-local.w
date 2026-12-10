// corpus.md §5.O.2 R-resume-value-clause-local ❌ R-HandOut

// A `resume` value becomes the op result of a body that may outlive the resuming code, so it may borrow the handler's state, what its fields borrow and, for the clause's own continuation, the perform site's frame, never a local of the clause or `finally` (`handed_value`, from `check_resume`). `get` resumes with `&x`, `park` parks the body, `get`'s clause returns and `x` ends, and `finally` resumes the body, which reads `*r` (§8.11). Cont-capture monitor.
//~ ERROR R-HandOut @8
//~ UNCHECKED violation cont-capture
effect P { once op get() -> &Int; once op park() -> Unit; }
handler H[al: Alloc](mut q: Queue[Unit, once]) for P {
    once get() cont k { let x = 5; resume k(&x); 0 }
    once park() cont k { push(self.q, k); 0 }
    finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
}
fn main[al: Alloc]() -> Int {
    with h = H[al](queue()) { let r = h.get(); h.park(); *r }
}
//| effect P { once op get() -> &Int; once op park() -> Unit; }
//| handler H(q: Queue[Unit, once]) for P {
//|     once get() cont k { let x = 5; resume k(&x); 0 }
//|     once park() cont k { push(self.q, k); 0 }
//|     finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
//| }
//| fn main() -> Int {
//|     with h = H(queue()) { let r = h.get(); h.park(); *r }
//| }
