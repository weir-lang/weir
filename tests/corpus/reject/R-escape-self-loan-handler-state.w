// corpus.md §5.S.2 R-escape-self-loan-handler-state ❌ R-Escape: a value holding a loan of its own field moved into a handler instance's state, whose clause reads through it (decision 10790)
// The constructor argument `s` depends on itself (R-Store clause 1), so the instance, which depends on its arguments' origins (R-Escape clause 6), depends on the moved `s`, and `h.get()` uses it (clause 9). Rust refuses the move (E0505). Unchecked, object-liveness reports `*self.v.b`.
//~ ERROR R-Escape @14
//~ UNCHECKED violation object-liveness
struct S: forget { a: Int, b: &Int }
effect G { tail op get() -> Int; }
handler H(v: S) for G {
    tail get() { *self.v.b }
}
fn main() -> Int {
    let x = 0;
    let s = S { a: 41, b: &x };
    s.b = &s.a;
    with h = H(s) { h.get() }
}
