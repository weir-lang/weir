// corpus.md §5.K.15 A-finally-own-op-resume-value ✅ `finally[c]` resumes the parked `peek` with `c.get()`, which returns `&self.n`

// The own capability's op results borrow the handler's state, which a `resume` value may borrow. Value 0, trace `five`. (kills `src/check/handlers.rs:717:17: delete field state from struct CapInfo expression in Checker<'p>::handler_local_ctx`) `finally[c]` resumes the parked `peek` with `c.get()`, which borrows the handler's state: a `resume` value may borrow it (R-HandOut).
//~ OUTCOME value 0
//~ TRACE five
effect Rd { once op peek() -> &Int; tail op get() -> &Int; }
handler H(n: Int, mut q: Queue[&Int, once]) for Rd {
    once peek() cont k { push(self.q, k); 0 }
    tail get() { &self.n }
    finally[c] { let k = pop(self.q); let p = c.get(); let r = resume k(p); drop_empty(self.q) }
}
fn main() -> Int {
    with h = H(5, queue()) { let p = h.peek(); if *p == 5 { event("five") } else { event("other") }; 1 }
}
//| finally[c] { let k = pop(self.q); let p = c.get(); let r = resume k(p); drop_empty(self.q) }
