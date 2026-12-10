// corpus.md §5.P.2 R-resume-clause-local-bound ❌ R-HandOut

// R-resume-value-clause-local with two `with`s of `H`: `get` resumes with a borrow of its own local `x`. The clause is checked once, so the error is reported once, at the `resume`. Unchecked, cont-capture monitor.
//~ ERROR R-HandOut @8
//~ UNCHECKED violation cont-capture
effect P { once op get() -> &Int; once op park() -> Unit; }
handler H[al: Alloc](mut q: Queue[Unit, once]) for P {
    once get() cont k { let x = 5; resume k(&x); 0 }
    once park() cont k { push(self.q, k); 0 }
    finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
}
fn main[al: Alloc]() -> Int {
    let a = with h = H[al](queue()) { h.park(); 1 };
    with h = H[al](queue()) { let r = h.get(); h.park(); *r +% a }
}
