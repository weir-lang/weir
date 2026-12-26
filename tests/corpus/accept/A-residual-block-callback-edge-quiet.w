// corpus.md §5.K.208 A-residual-block-callback-edge-quiet ✅ R-Envelope: R-residual-block-callback-edge's neighbours: a closure that takes no edge, one through a clause whose op says so, and a function bounded by the limit itself (value 6)
//~ OUTCOME value 6
limit q = names any edges {};
effect Go { tail op go(f: fn() -> Int within q) -> Int; }
handler H for Go shared { tail go(f: fn() -> Int) { within q { f() } } }
fn h(f: fn() -> Int) -> Int { within q { f() } }
fn b(f: fn() -> Int) -> Int within q { within q { f() } }
fn main() -> Int { h(|| -> Int { 1 }) +% b(|| -> Int { 2 }) +% with g = H { g.go(|| -> Int { 3 }) } }
