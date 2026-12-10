// corpus.md §5.P R-bound-pub-undeclared ❌ R-Bound

// As A-bound-infer-linear-live with `pub fn h`: a `pub` function's bound is what it declares, and its body needs `park: linear`. R-Bound at the parameter, with the step to declare.
//~ ERROR R-Bound @8
effect Park { once op park() -> Unit; }
handler Lin for Park { linear park() cont k { resume k(()) } }
struct L: linear {}
pub fn h[c: Park](l: L) -> L { c.park(); l }
fn main() -> Int { with c = Lin { let l = h[c](L {}); discard l }; 1 }
