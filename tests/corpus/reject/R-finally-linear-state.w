// corpus.md §5.M.2 R-finally-linear-state ❌ R-Linear

// `finally` is the last code to see handler state: a linear field it leaves unconsumed is lost (linear monitor).
//~ ERROR R-Linear @8
//~ UNCHECKED violation linear
struct Tx: linear {}
effect Get { tail op get() -> Int; }
handler H(t: Tx) for Get { tail get() { 1 } finally { () } }
fn main() -> Int { with g = H(Tx {}) { g.get() } }
