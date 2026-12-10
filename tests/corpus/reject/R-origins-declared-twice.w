// corpus.md §5.K.49 R-origins-declared-twice ❌ W-Type: a result declares its origins on one borrow, never on two, whether nested or in two type arguments
// (kills the six `src/check/driver.rs` mutants of `Checker<'p>::check_sig_origins::declaring`: `-> 0`, `-> 1`, its `+` → `-` and `*`, and its deleted `Ty::Borrow` and `Ty::Named` arms) `declaring` counts the borrows carrying a declared origin: two inside a struct's type arguments (`two`) and two nested (`nested`) are each one W-Type at the result. Static only.
//~ ERROR W-Type @6
//~ ERROR W-Type @7
struct P<A, B>: forget { a: A, b: B }
fn two(x: &Int) -> P<&{x} Int, &{x} Int> { P<&Int, &Int> { a: x, b: x } }
fn nested(x: &&Int) -> &{x} &{x} Int { x }
fn main() -> Int { 0 }
