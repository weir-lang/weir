// corpus.md §5.K.155 R-store-replace-two-hops-of-state ❌ R-Store: as R-store-callee-two-hops-of-state, the store made by `replace`: a built-in's operand lands where an assignment does (decision 16260)
//~ ERROR R-Store @5
//~ UNCHECKED violation borrow-liveness
effect F { tail op go(a: keep &Int) -> Unit; }
handler H(mut q: &mut &mut &Int) for F { tail go(a: &Int) { let o = replace(&mut **self.q, &*a); } }
fn main() -> Int {
    let z = 7; let u = 4; let i = &z; let p = &mut i;
    with h = H(&mut p) { { let w = 3; h.go(&w) } };
    *i
}
