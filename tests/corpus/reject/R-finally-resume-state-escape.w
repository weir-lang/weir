// corpus.md §5.K.15 R-finally-resume-state-escape ❌ R-Escape

// As R-resume-value-state-escape, where `finally` resumes the stored `peek` continuation with `&self.n`. The silent check of a `finally` that writes `resume` makes `peek`'s result borrow the state; unchecked, object-liveness monitor. (kills `src/check/handlers.rs:40:5: replace writes_resume -> bool with false`, `src/check/handlers.rs:41:34: replace |= with &= in writes_resume`)
//~ ERROR R-Escape @15
//~ ERROR R-Escape @16
//~ UNCHECKED violation object-liveness
effect Rd { once op peek() -> &Int; }
handler H(n: Int, mut q: Queue[&Int, once]) for Rd {
    once peek() cont k { push(self.q, k); 0 }
    finally { let k = pop(self.q); let r = resume k(&self.n); drop_empty(self.q) }
}
fn main() -> Int {
    let y = 1;
    let q = &y;
    with h = H(5, queue()) { q = h.peek(); 0 };
    *q
}
//| finally { let k = pop(self.q); let r = resume k(&self.n); drop_empty(self.q) }
