// corpus.md §5.L.18 R-abort-tail-clause ❌ W-Abort

// A `tail` clause cannot `abort`: only a `fallible` clause has an abort exit.
//~ ERROR W-Abort @6
effect Get { tail op get() -> Int; }
handler H for Get { tail get() { abort(1) } }
fn main() -> Int { with g = H { g.get() } }
//| effect Get { tail op get() -> Int; }
//| handler H for Get { tail get() { abort(1) } }
//| fn main() -> Int { with g = H { g.get() } }
