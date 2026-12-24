// corpus.md §5.K.155 R-store-callee-two-hops-of-state ❌ R-Store: a clause hands a callee `&mut **self.q`, two dereferences past the state, which stores a borrow of the perform site there: where the store or the write lands is the walk of R-Store clause 9 (decision 16260)
//~ ERROR R-Store @6
//~ UNCHECKED violation frozen-referent
fn put(q: &mut &Int, v: &Int) -> Unit { *q = v; }
effect F { tail op go(a: keep &mut Int) -> Unit; }
handler H(mut q: &mut &mut &Int) for F { tail go(a: &mut Int) { put(&mut **self.q, &*a); } }
fn main() -> Int {
    let z = 7; let u = 4; let i = &z; let p = &mut i;
    with h = H(&mut p) { h.go(&mut u) };
    u = 5;
    *i
}
