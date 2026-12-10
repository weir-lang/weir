// corpus.md §5.P R-bound-once-supply-linear-live ❌ R-Bound

// The same `h` (as A-bound-infer-linear-live) called with a `once` handler that cancels: R-Bound at the capability argument, with a note at the body line that forced `park: linear`. Unchecked, the cancel drops `l` (linear monitor).
//~ ERROR R-Bound @10
//~ UNCHECKED violation linear
effect Park { once op park() -> Unit; }
handler Cancel for Park { once park() cont k { cancel k } }
struct L: linear {}
fn h[c: Park](l: L) -> L { c.park(); l }
fn main() -> Int { with c = Cancel { let l = h[c](L {}); discard l }; 1 }
