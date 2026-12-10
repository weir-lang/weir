// corpus.md §5.R.4 A-shared-state-cell-exclusive-receiver ✅ value 12: the borrows R-shared-state-cell-* refuse, `&mut self.n`, `&self.n`, `&self.s.a`, `array_ref(&self.v, …)` and `match &self.e`, under an exclusive receiver
// R-SharedState clause 8 (design decision 87; decisions 8061, 8065) is about clauses of a `shared` handler, whose every clause may write a `mut` field in place while a borrow of it is held elsewhere; an exclusive receiver's clauses run one at a time, and R-Loan's receiver loan covers what they lend. Values: `n` 2, `s.a` 1, `v[0]` 4, payload 5.
//~ OUTCOME value 12
struct S: forget copy { a: Int, b: Int }
enum Slot: forget copy { Full(Int), Empty }
fn put(q: &mut Int, d: Int) -> Unit { *q = *q +% d }
effect E { tail op bump() -> Int; }
handler X(mut n: Int, mut s: S, mut v: Array[2] Int, mut e: Slot) for E {
    tail bump() {
        put(&mut self.n, 1);
        let p = &self.n;
        let q = &self.s.a;
        let r = array_ref(&self.v, 0usize);
        let m = match &self.e { Full(x) => *x, Empty => 0 };
        *p +% *q +% *r +% m
    }
}
fn main() -> Int { with h = X(1, S { a: 1, b: 2 }, [4, 3], Full(5)) { h.bump() } }
