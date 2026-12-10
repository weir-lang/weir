// corpus.md §5.P R-bound-declared-quiet ❌ R-Bound

// `pub fn h[c: Rd quiet]` supplied a `shared` handler whose `once` clause suspends on an `Io` capability: its clauses reach a scheduling point though it holds no receiver loan there. `h` declares `quiet`; `Wait`'s clause suspends on `io` (a shared receiver, so it holds no loan there).
//~ ERROR R-Bound @9
effect Rd { once op read() -> Int; }
handler Pass for Io shared { linear readable() cont k { resume k(()) } }
handler Wait[io: Io] for Rd shared { once read() cont k { io.readable(); resume k(1) } }
pub fn h[c: Rd quiet]() -> Int { c.read() }
fn main() -> Int { with p = Pass { with c = Wait[p] { h[c]() } } }
