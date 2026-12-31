// corpus.md §5.P.1 R-escape-callee-stores-its-capabilitys-answer ❌ R-Escape: a function stores through its `&mut` parameter what its capability answered, a borrow of the instance's state: the caller's `q` holds it past the `with`, by the call itself and by a call in between (R-HandOut clause 3)
//~ ERROR R-Escape @14
//~ ERROR R-Escape @15
//~ ERROR R-Escape @16
//~ UNCHECKED violation object-liveness
effect Rd { tail op peek() -> &Int; }
handler S(n: Int) for Rd { tail peek() { &self.n } }
fn put[c: Rd](o: &mut &Int) -> Unit { *o = c.peek(); }
fn on[c: Rd](o: &mut &Int) -> Unit { put[c](&mut *o); }
fn main() -> Int {
    let x = 5;
    let q = &x;
    let u = &x;
    with h = S(1) { put[h](&mut q); 0 };
    with h = S(1) { on[h](&mut u); 0 };
    *q +% *u
}
