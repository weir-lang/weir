// corpus.md §5.G A-rt-extern-row-vouches-foreign ✅ an extern with a declared row, whose simulated body calls an extern with none, is called from `realtime` code
// A declared row is a trust assertion over the foreign code (R-NoAmbient clause 1): the graph follows the body only for `diverge`, so `inner_c`'s `foreign` is not `via`'s. The `effect-row` monitor leaves an extern an extern's body calls to the outer one's row likewise (core.md §8.22).
//~ OUTCOME value 2
extern "C" fn inner_c(a: Int) -> Int { a +% 1 }
extern "C" fn outer_c(a: Int) -> Int with { Signal } { inner_c(a) }
fn via() -> Int within realtime { outer_c(1) }
fn main() -> Int { via() }
