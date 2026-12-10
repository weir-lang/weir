// corpus.md §5.M.3 R-clause-value-borrows-state ❌ R-HandOut

// A `once` clause's value is the `with`'s value; borrowing handler state, it would outlive the state (object-liveness monitor).
//~ ERROR R-HandOut @7
//~ UNCHECKED violation object-liveness
effect Park { once op park() -> Unit; }
handler H(n: Int) for Park { once park() cont k { cancel k; &self.n } }
fn main() -> Int { let x = 1; let r = with p = H(1) { p.park(); &x }; *r }
