// corpus.md §5.P R-bound-declared-forget ❌ R-Bound

// `pub fn h[c: Rd forget]` supplied a `destruct` handler. `h` declares `forget`; `D` is `destruct`.
//~ ERROR R-Bound @8
effect Rd { tail op read() -> Int; }
handler D for Rd destruct { tail read() { 1 } }
pub fn h[c: Rd forget]() -> Int { c.read() }
fn main() -> Int { with c = D { h[c]() } }
