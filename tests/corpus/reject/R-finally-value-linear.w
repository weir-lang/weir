// corpus.md §5.L.3 R-finally-value-linear ❌ R-Linear

// Nothing receives the value of `finally`, so a linear value it ends with is dropped (linear monitor).
//~ ERROR R-Linear @8
//~ UNCHECKED violation linear
struct L: linear { x: Int }
effect E { tail op ping() -> Unit; }
handler H for E { tail ping() { () } finally { L { x: 1 } } }
fn main() -> Int { with h = H { h.ping(); 1 } }
//| handler H for E { tail ping() { () } finally { L { x: 1 } } }
