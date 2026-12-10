// corpus.md §5.P A-bound-infer-minimal ✅ `fn f[e: Rd]() -> Int { let p = e.peek(); e.bump(); *p }` needs `shared` for `e`

// R-Loan at `e.bump()` (the borrow `p` of `e`'s state where `e` is entered) blames `e`'s receiver. R-Migrate there (`p` held at `e.bump()`, a migration point under the default bound) blames its event fact, `e`'s `any`. So `f` infers `any` and `shared`, and `fn o[e: Rd]() -> Int { f[e]() }` infers both from R-Bound at `f[e]`. The `shared` handler that does not migrate satisfies them. Value 2. (Decision 120's search found `shared` alone; decision 126.) `f` needs `shared` for `e`; the `any` inference kept first is dropped, so `o` can pass `shared` on. `S` lends `self.k`, a field it does not declare `mut`, and writes `n`: it lent its `mut` `n`, a cell no `shared` clause borrows since R-SharedState clause 8 (decisions 8061, 8062); inference reads the signatures only, so the bounds are unchanged.
//~ OUTCOME value 2
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler S(k: Int, mut n: Int) for Rd shared { tail peek() { &self.k } tail bump() { self.n = self.n +% 1 } }
fn f[e: Rd]() -> Int { let p = e.peek(); e.bump(); *p }
fn o[e: Rd]() -> Int { f[e]() }
fn main() -> Int { with h = S(2, 1) { o[h]() } }
