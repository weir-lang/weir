// corpus.md §5.K.208 R-residual-block-runs-a-clause-callback ❌ R-Residual: A-residual-block-runs-a-clause-callback's neighbour: the op declares no limit, so nothing holds what the clause's block runs
// The perform holds its closure to the op's declaration alone, so this one calls an extern inside the block. Unchecked, `effect-row` fires there.
//~ ERROR R-Residual @8
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
effect Go { tail op go(f: fn() -> Int) -> Int; }
handler H for Go { tail go(f: fn() -> Int) { within soft { f() } } }
fn main() -> Int { with g = H { g.go(|| -> Int { poke(3) }) } }
