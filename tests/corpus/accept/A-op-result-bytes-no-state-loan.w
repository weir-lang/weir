// corpus.md §5.K.48 A-op-result-bytes-no-state-loan ✅ R-Loan: an op returning `&Bytes` lends no state of a handler whose fields hold an `A` and the `&Bytes`: raw storage matches only raw storage, so a perform that writes the state while the result is held is no loan conflict (value 4)
// (kills `src/check/handlers.rs:80:21: replace && with || in same_shape`) `same_shape` lets raw storage match only raw storage: the `&Bytes` result cannot point at `A` or its `Int`, so `state_lends` is false (decision 647).
//~ OUTCOME value 4
struct A: forget copy { x: Int }
effect E { tail op get() -> &Bytes; tail op bump() -> Unit; }
handler H(mut a: A, r: &Bytes) for E { tail get() { self.r } tail bump() { self.a.x = self.a.x +% 1; } }
fn main() -> Int {
    let b: Bytes[4] = bytes_new(4);
    with h = H(A { x: 0 }, &b) { let p = h.get(); h.bump(); wrap<usize, Int>(bytes_len(p)) }
}
