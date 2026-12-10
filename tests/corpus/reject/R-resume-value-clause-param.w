// corpus.md §5.O.2 R-resume-value-clause-param ❌ R-HandOut: R-resume-value-clause-local with the clause's parameter in place of its local
// Decision 3480's hunt: a `resume` value may borrow no parameter of the clause (R-HandOut clause 2). `get` resumes with `&x`, `park` parks the body, the clause returns and `x` ends, and `finally` resumes the body, which reads `*r`.
//~ ERROR R-HandOut @7
//~ UNCHECKED violation cont-capture
effect P { once op get(x: Int) -> &Int; once op park() -> Unit; }
handler H[al: Alloc](mut q: Queue[Unit, once]) for P {
    once get(x: Int) cont k { resume k(&x); 0 }
    once park() cont k { push(self.q, k); 0 }
    finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
}
fn main[al: Alloc]() -> Int {
    with h = H[al](queue()) { let r = h.get(5); h.park(); *r }
}
