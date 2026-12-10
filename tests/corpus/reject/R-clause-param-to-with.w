// corpus.md §5.L.4 R-clause-param-to-with ❌ R-HandOut

// The `once` clause parks the body and returns its borrow parameter as the `with`'s value, which outlives the body's frames (borrow-liveness monitor). The `once` clause parks the body and returns its borrow parameter as the `with`'s value; the body's frames end before the value is read. The body's own tail borrows `main`'s `w`, so only the clause's escape is reported.
//~ ERROR R-HandOut @8
//~ UNCHECKED violation borrow-liveness
effect P { once op park(x: &Int) -> Unit; }
handler H(mut q: Queue[Unit, once]) for P {
    once park(x: &Int) cont k { push(self.q, k); x }
    finally { let k = pop(self.q); cancel k; drop_empty(self.q) }
}
fn main() -> Int { let w = 7; let r = with p = H(queue()) { let z = 5; p.park(&z); &w }; *r }
//| once park(x: &Int) cont k { push(self.q, k); x }
