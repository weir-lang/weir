// corpus.md §5.W.10 R-unsafe-portable-unknown-param ❌ W-Name: `unsafe portable(U)` naming no type parameter
// The assertion lists the type parameters whose portability the struct's follows.
//~ ERROR W-Name @4
struct Box2<T>: forget unsafe portable(U) { x: Int }
fn main() -> Int { 0 }
