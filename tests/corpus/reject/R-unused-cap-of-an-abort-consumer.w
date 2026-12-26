// corpus.md §5.K.208 R-unused-cap-of-an-abort-consumer ❌ R-UnusedCap: a value's canonical consumer is called with what the abort path has, and still may not take a capability it never uses
// Found by breaking the self-hosted check: with a mutant of `taken` (unused.weir) it told otherwise, and no other case showed it.
//~ ERROR R-UnusedCap @8
//~ UNCHECKED outcome
effect Sink<T> {}
#[on_abort = abort_pair]
struct Pair<A: copy, B: copy>: linear {}
fn abort_pair<B: copy, A: copy>[s: Sink<B>](p: Pair<B, A>) -> Unit { discard p }
fn main() -> Int { 0 }
