// corpus.md §5.S.2 R-loan-received-recursive-generic-expansive ❌ W-Type: `N<T>` borrows `N<N<T>>`, its type parameter instantiated at the type itself, so the positions below a received `&N<Int>` grow without end; their stand-ins are one per declaration (decision 7266)
// The expansive use is W-Type's, and the body is checked anyway: below `*x` the position types are `&N<N<Int>>`, `&N<N<N<Int>>>`, …, all one declaration, so the walk keys them by it (`position_key`, as `Index::seen_key` does) and ends at once. Keyed by instance it would not end.
//~ ERROR W-Type @4
struct N<T>: destruct { a: T, r: &N<N<T>> }
fn f(x: &N<Int>) -> Int { 5 }
fn main() -> Int { 1 }
