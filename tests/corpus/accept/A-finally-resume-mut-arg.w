// corpus.md §5.K.15 A-finally-resume-mut-arg ✅ `finally` resumes the parked `get` with `&self.n`, and the body earlier performed `once fill(m: &mut &Int)`

// `fill`'s result carries no borrow, so values resumed from handler state are not stored through its `&mut` argument, and `r` outlives the `with` (R-HandOut). Value 3, trace `got`. (kills `src/check/handlers.rs:933:60: replace match guard ret_borrows with true in Checker<'p>::clause_precheck`)
//~ OUTCOME value 3
//~ TRACE got
effect Ex { once op get() -> &Int; once op fill(m: &mut &Int) -> Unit; }
handler X(n: Int, mut q: Queue[&Int, once]) for Ex {
    once get() cont k { push(self.q, k); 0 }
    once fill(m: &mut &Int) cont k { resume k(()) }
    finally { let k = pop(self.q); let r = resume k(&self.n); drop_empty(self.q) }
}
fn main() -> Int {
    let y = 3;
    let r = &y;
    with h = X(5, queue()) { h.fill(&mut r); let p = h.get(); event("got"); *p };
    *r
}
//| with h = X(5, queue()) { h.fill(&mut r); let p = h.get(); event("got"); *p };
