// corpus.md §5.L.5 A-cont-finally-resume-int ✅ W-Type

// The same `finally` (as R-cont-resume-wrong-type) resuming with `5`; the body continues with it. `finally` resumes a parked `Cont[Int, once]` with an `Int`; the body continues with it.
//~ OUTCOME value ()
//~ TRACE six
effect Get { once op get() -> Int; }
handler Later(mut q: Queue[Int, once]) for Get {
    once get() cont k { push(self.q, k) }
    finally { let k = pop(self.q); resume k(5); drop_empty(self.q) }
}
fn main() -> Unit { with g = Later(queue()) { let n = g.get(); let m = n +% 1; if m == 6 { event("six") } else { event("other") } } }
