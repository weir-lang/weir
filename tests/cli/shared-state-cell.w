struct S: forget copy { a: Int, b: Int }
fn put(q: &mut Int, d: Int) -> Unit { *q = *q +% d }
effect E { tail op get() -> Int; tail op bump() -> Unit; }
handler H(mut n: Int, mut s: S, mut v: Array[2] Int, k: Int) for E shared {
    tail get() { let p = &self.n; let q = &self.s.a; let r = array_ref(&self.v, 0usize); let f = &self.k; *p +% *q +% *r +% *f }
    tail bump() { put(&mut self.n, 1) }
    finally { let p = &self.n; () }
}
fn main() -> Int { with h = H(1, S { a: 1, b: 2 }, [3, 4], 5) { h.bump(); h.get() } }
