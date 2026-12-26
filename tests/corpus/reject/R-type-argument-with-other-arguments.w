// corpus.md §5.K.207 R-type-argument-with-other-arguments ❌ W-Type: a call given a borrow of a type with other type arguments than its parameter's, by a function whose result borrows
// The self-hosted check walked the two types side by side and halted.
//~ ERROR W-Type @7
//~ UNCHECKED outcome
struct Two<A, B>: forget copy { a: A, b: B }
fn first(l: &mut Option<&Int>, b: &Two<Int, Int>) -> &mut Option<&Int> { l }
fn main() -> Unit { let o = None<&Int>; let n = 1; first(&mut o, &n); () }
