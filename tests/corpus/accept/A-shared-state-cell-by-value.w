// corpus.md §5.R.4 A-shared-state-cell-by-value ✅ value 2125: a `shared` clause reads its `mut` fields by copy and writes them by assignment, `replace` and `array_replace`, reads an element by `array_get`, matches a copy, and borrows a field declared without `mut`
// The neighbours of the R-shared-state-cell-* cases (R-SharedState clause 8, design decision 87; decisions 8061, 8065). `C` changes a copy `d` of `n` through `&mut d`, assigns it back, and lends `&self.k`, frozen: 11 + 10 = 21. `R` replaces the struct in `s` and an element of `v`, reads an element by `array_get` (its result holds no borrow) and matches `self.e` by value: old `a` 1, new `b` 4, element 6, old element 5, new element 7, payload 2, 25.
//~ OUTCOME value 2125
struct S: forget copy { a: Int, b: Int }
enum Slot: forget copy { Full(Int), Empty }
fn put(q: &mut Int, d: Int) -> Unit { *q = *q +% d }
fn look(q: &Int) -> Int { *q }
effect E { tail op bump() -> Int; }
handler C(mut n: Int, k: Int) for E shared {
    tail bump() { let d = self.n; put(&mut d, self.k); self.n = d; look(&self.k) +% self.n }
}
handler R(mut s: S, mut v: Array[2] Int, mut e: Slot) for E shared {
    tail bump() {
        let old = replace(&mut self.s, S { a: 3, b: 4 });
        let w = array_get(&self.v, 1usize);
        let o = array_replace(&mut self.v, 0usize, 7);
        let m = match self.e { Full(x) => x, Empty => 0 };
        old.a +% self.s.b +% w +% o +% array_get(&self.v, 0usize) +% m
    }
}
fn main() -> Int {
    let a = with h = C(1, 10) { h.bump() };
    let b = with h = R(S { a: 1, b: 2 }, [5, 6], Full(2)) { h.bump() };
    a *% 100 +% b
}
