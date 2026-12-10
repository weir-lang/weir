// corpus.md §5.S.2 A-state-lend-shared-two-results ✅ value 2: two results of a `shared` receiver's `peek` (`&*self.h` over `h: &mut Int`), a shared use between, both read inside the `with`
// The results borrow the state (decision 7805), shared; a `shared` receiver's uses are shared, its clauses write nothing through the state's `&mut`, and `finally` runs after both reads.
//~ OUTCOME value 2
effect Pk2 { tail op peek() -> &Int; tail op poke() -> Unit; }
handler HP(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } tail poke() { } finally { *self.h = 9 } }
fn main() -> Int { let n = 1; with c = HP(&mut n) { let p = c.peek(); let q = c.peek(); c.poke(); *p +% *q } }
