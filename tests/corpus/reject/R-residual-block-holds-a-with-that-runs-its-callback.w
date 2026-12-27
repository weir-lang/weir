// corpus.md §5.K.208 R-residual-block-holds-a-with-that-runs-its-callback ❌ R-Residual, R-Envelope: A-residual-block-holds-a-with-that-runs-its-callback's neighbour: the closure the block's own perform supplies calls an extern, which the limit excludes
//~ ERROR R-Envelope @9
//~ ERROR R-Residual @9
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
effect Go { tail op go(f: fn() -> Int within soft) -> Int; }
handler H for Go { tail go(f: fn() -> Int) { f() } }
fn main() -> Int { within soft { with g = H { g.go(|| -> Int { poke(1) }) } } }
