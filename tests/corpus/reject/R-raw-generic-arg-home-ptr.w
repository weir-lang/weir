// corpus.md §5.K.50 R-raw-generic-arg-home-ptr ❌ R-Kinds, R-Linear: a type argument `Ptr[home] Tok` points into the holder's own storage, which owns the linear `Tok`, so `Outer<Int>` is linear
// (kills `src/check/index.rs:852:69: replace match guard r == HOME with false in Index<'p>::destr_in`) A-raw-generic-heap-ptr-not-owned's neighbour. Static only.
//~ ERROR R-Kinds @7
//~ ERROR R-Linear @8
struct Tok: linear { n: Int }
struct W<T>: forget { x: T }
struct Outer<U>: forget { w: W<Ptr[home] Tok>, u: U }
fn g(o: Outer<Int>) -> Int { 0 }
fn main() -> Int { 0 }
