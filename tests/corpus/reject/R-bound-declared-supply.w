// corpus.md §5.P R-bound-declared-supply ❌ R-Bound

// The declared bound of A-bound-pub-declared, supplied a `once` handler that cancels. Unchecked, linear monitor. A declared bound is what callers must satisfy: `Cancel`'s `park` is `once`, `h` declares `linear`; unchecked, the cancel drops `l`.
//~ ERROR R-Bound @10
//~ UNCHECKED violation linear
effect Park { once op park() -> Unit; }
handler Cancel for Park { once park() cont k { cancel k } }
struct L: linear {}
pub fn h[c: Park { park: linear }](l: L) -> L { c.park(); l }
fn main() -> Int { with c = Cancel { let l = h[c](L {}); discard l }; 1 }
