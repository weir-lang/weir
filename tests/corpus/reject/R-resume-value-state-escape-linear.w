// corpus.md §5.O.2 R-resume-value-state-escape-linear ❌ R-Escape

// As R-resume-value-state-escape with `linear peek() cont k { resume k(&self.n) }`. Object-liveness monitor.
//~ ERROR R-Escape @12
//~ ERROR R-Escape @13
//~ UNCHECKED violation object-liveness
effect Rd { linear op peek() -> &Int; }
handler H(n: Int) for Rd { linear peek() cont k { resume k(&self.n) } }
fn main() -> Int {
    let y = 1;
    let q = &y;
    with h = H(5) { q = h.peek(); 0 };
    *q
}
