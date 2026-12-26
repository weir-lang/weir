// corpus.md §5.K.208 R-const-functions-that-reach-c-through-a-declaration-and-by-themselves ❌ R-Comptime, R-Canon: `h` calls the C function itself; `g` reaches it through the handler declared for `Int`, which its trait's row does not admit
// Found by breaking the self-hosted check: with a mutant of `crossings` (reach.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Canon @9
//~ ERROR R-Comptime @11
//~ UNCHECKED ill-formed
extern "C" fn cc(n: Int) -> Int { n }
effect K<Self_> { tail op k(x: &Self_) -> Int; }
handler Ki for K<Int> { tail k(x: &Int) { cc(*x) } }
canon K<Int> = Ki;
const fn g(n: Int) -> Int { with h = canon K<Int> { h.k(&n) } }
const fn h(n: Int) -> Int { if n > 0 { cc(n) } else { h(n -% 1) } }
const J: Int = g(3);
fn main() -> Int { J }
