// corpus.md §5.K.45 A-op-result-other-struct-no-state-loan ✅ R-Loan: an op returning `&B` lends no state of a handler whose fields hold an `A` and an `&B`: the result borrows only what the fields borrow, so a perform that writes the state while it is held is no loan conflict
// `same_shape` matches a struct only by name, and a result whose borrow targets are known lends the state only when one matches a field's place (`state_lends`, decision 647). Value 7.
//~ OUTCOME value 7
struct A: forget copy { x: Int }
struct B: forget copy { y: Int }
effect E { tail op get() -> &B; tail op bump() -> Unit; }
handler H(mut a: A, r: &B) for E { tail get() { self.r } tail bump() { self.a.x = self.a.x +% 1; } }
fn main() -> Int {
    let b = B { y: 7 };
    with h = H(A { x: 0 }, &b) { let p = h.get(); h.bump(); p.y }
}
