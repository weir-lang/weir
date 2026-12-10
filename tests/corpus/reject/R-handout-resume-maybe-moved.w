// corpus.md §5.O.2 R-handout-resume-maybe-moved ❌ R-HandOut: R-handout-abort-maybe-moved through a `resume` value, which the parked body reads after the clause ended
// Decision 3650. As R-resume-value-clause-local: `get` resumes with a borrow of `a` on the `false` path, `park` parks the body, `get`'s clause returns and `a` ends, and `finally` resumes the body, which reads `r.x`. Cont-capture monitor.
//~ ERROR R-HandOut @12
//~ UNCHECKED violation cont-capture
struct P: forget { x: Int }
fn eat(p: P) -> Int { p.x }
effect E { once op get(c: Bool) -> &P; once op park() -> Unit; }
handler H[al: Alloc](mut q: Queue[Unit, once]) for E {
    once get(c: Bool) cont k {
        let a = P { x: 7 };
        let b = P { x: 9 };
        resume k(if c { eat(a); &b } else { eat(b); &a });
        0
    }
    once park() cont k { push(self.q, k); 0 }
    finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
}
fn main[al: Alloc]() -> Int {
    with h = H[al](queue()) { let r = h.get(coin()); h.park(); r.x }
}
