// corpus.md §5.V R-generic-forget-T ❌ R-Forget
// An abstract `T` has `destr(T) = destruct`, so `forget x` is rejected (R-Forget).
//~ ERROR R-Forget @5
struct G: destruct { n: Int } drop { event("drop") }
fn leak_t<T>(x: T) -> Unit { forget x }
fn main() -> Unit { leak_t<G>(G { n: 1 }) }
