// corpus.md §5.P A-bound-pub-declared ✅ As R-bound-pub-undeclared with `pub fn h[c: Park { park: linear }]`

// Value 1.
//~ OUTCOME value 1
effect Park { once op park() -> Unit; }
handler Lin for Park { linear park() cont k { resume k(()) } }
struct L: linear {}
pub fn h[c: Park { park: linear }](l: L) -> L { c.park(); l }
fn main() -> Int { with c = Lin { let l = h[c](L {}); discard l }; 1 }
