// corpus.md §5.D.1 A-cancelled-answer-tail ✅ R-Clause clause 13: a clause's tail `resume` of a cancelled body's cleanup hands what it gives to the `cancel` that is unwinding the body, which drops it, so the `with` may have any answer type
// `a`'s clause cancels the body, whose guard's glue suspends in `b`'s clause; that one resumes it in tail position, and `a`'s clause gives the `with`'s `Box`.
//~ OUTCOME value 7
//~ TRACE cleanup, resumed
effect E { once op a() -> Unit; linear op b() -> Unit; }
struct B: destruct { n: Int } drop[e: E] { event("cleanup"); e.b(); event("resumed") }
handler H[al: Alloc]() for E {
    once a() cont k { cancel k; new[al] (7) }
    linear b() cont k { resume k(()) }
}
fn main[al: Alloc]() -> Int {
    let r = with h = H[al]() { let b = B { n: 1 }; h.a() on_abort { destroy[h] b }; destroy[h] b; new[al] (9) };
    let v = *r;
    destroy[al] r;
    v
}
