// corpus.md §5.O.4 A-loan-state-cap-params-unlent ✅ R-loan-state-cap-params' neighbour: the instance supplied for `e` hands out what its field borrows, never its state, so `f`'s loan of `e`'s state is of no instance at the call

// `fn f[c: X, e: Rd]() -> Int { let p = e.peek(); c.x(); *p }` records the loan of `e`'s state where `c` is entered, since inside `f` an op result of `e` may borrow its state (R-Loan clause 3). Here `e = h`, `H(r: &Int)`, whose `peek` hands out `self.r`, what its field borrows: its clauses' declared results (R-HandOut clauses 4–5) lend neither its state nor a Δ_inst's, so no borrow `f` takes through `e` is a loan of `h`'s state, and `c = G[h]` entering `h` meets none (`handed_lent`). `G`'s `x` reads through `h` again. Value 7.
//~ OUTCOME value 7
effect Rd { tail op peek() -> &Int; }
handler H(r: &Int) for Rd { tail peek() { self.r } }
effect X { tail op x() -> Unit; }
handler G[e: Rd] for X { tail x() { let q = e.peek(); () } }
fn f[c: X, e: Rd]() -> Int { let p = e.peek(); c.x(); *p }
fn main() -> Int { let n = 7; with h = H(&n) { with g = G[h] { f[g, h]() } } }
