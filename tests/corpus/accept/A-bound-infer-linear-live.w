// corpus.md §5.P A-bound-infer-linear-live ✅ `fn h[c: Park](l: L) -> L { c.park(); l }` holds a linear `l` across `c.park()`

// inference narrows `park` from `once` to `linear`, which the supplied `linear` handler satisfies. Value 1. `h` holds a linear `l` across `c.park()`: inference narrows `park` to `linear`, which `Lin` satisfies.
//~ OUTCOME value 1
effect Park { once op park() -> Unit; }
handler Lin for Park { linear park() cont k { resume k(()) } }
struct L: linear {}
fn h[c: Park](l: L) -> L { c.park(); l }
fn main() -> Int { with c = Lin { let l = h[c](L {}); discard l }; 1 }
