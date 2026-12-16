// corpus.md §5.K.48 A-op-result-bytes-no-state-loan ✅ R-Loan: an op returning `&Slice u8` lends no state of a handler whose fields hold an `A` and the `&Slice u8`: raw storage matches only raw storage, so a perform that writes the state while the result is held is no loan conflict (value 4)
// (kills `src/check/handlers.rs:80:21: replace && with || in same_shape`) `same_shape` lets raw storage match only raw storage: the `&Slice u8` result cannot point at `A` or its `Int`, so `state_lends` is false (decision 647).
//~ OUTCOME value 4
struct A: forget copy { x: Int }
effect E { tail op get() -> &Slice u8; tail op bump() -> Unit; }
handler H(mut a: A, r: &Slice u8) for E { tail get() { self.r } tail bump() { self.a.x = self.a.x +% 1; } }
fn main() -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    with h = H(A { x: 0 }, array_view(&b)) { let p = h.get(); h.bump(); wrap<usize, Int>(bytes_len(p)) }
}
