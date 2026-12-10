// corpus.md §5.K.15 A-loan-inst-caps-resume-result ✅ A `once` clause resumes with `e.peek()`, which borrows the state of `[caps]` capability `h`; that state outlives the clause like `*self`, so `handed_value` admits it

// Value 2. A `once` clause resumes with an op result of its `[caps]` capability `e`, which borrows `h`'s state; `h` outlives the `with`, so the `resume` value may borrow it.
//~ OUTCOME value 2
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect P { once op park() -> &Int; }
handler Q[e: Rd] for P { once park() cont k { e.bump(); resume k(e.peek()) } }
fn main() -> Int { with h = H(1) { let v = with q = Q[h] { let p = q.park(); *p }; v } }
