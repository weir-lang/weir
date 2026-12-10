// corpus.md §5.K.10 R-resume-callback-finally ❌ R-Envelope

// As R-resume-callback-clause, with the resume in `finally` while `self.q` is still held (linear monitor). `finally` resumes the parked body, whose call of `g` then runs inside it: `finally` is cleanup once an abort may cross the `with`, so `g` must not abort (R-Envelope, R-OnAbort).
//~ ERROR R-Envelope @12
//~ UNCHECKED violation linear
effect Park { once op park() -> Unit; }
handler H(mut q: Queue[Unit, once]) for Park {
    once park() cont k { push(self.q, k) }
    finally { let j = pop(self.q); resume j(()); drop_empty(self.q) }
}
fn h(g: fn() -> Unit) -> Unit { with p = H(queue()) { p.park(); g() } }
fn main[t: Throw]() -> Int { h(|| -> Unit { t.throw("x") }); 0 }
