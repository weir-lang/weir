// corpus.md §5.K A-handout-state-lend-unwritten-struct ✅ a field not declared `mut` whose type reaches no `&mut` at any depth, a struct holding a shared borrow and an array, leaves its clause by `&`: no clause or `finally` writes `self.p` or what it reaches while the `with` body runs, so `q` outlives `bump`'s write of `self.n` (R-HandOut clause 8)
//~ OUTCOME value 7
// --- shared setup ---
struct P: forget copy { a: Array[2] Int, r: &Int }
effect Rd { tail op peek() -> &P; tail op bump() -> Int; }
handler H(p: P, mut n: Int) for Rd shared {
    tail peek() { &self.p }
    tail bump() { self.n = self.n +% 1; self.n }
}
fn main() -> Int {
    let z = 4;
    with h = H(P { a: [1, 2], r: &z }, 0) { let q = h.peek(); let b = h.bump(); *(*q).r +% array_get(&(*q).a, 1usize) +% b }
}
