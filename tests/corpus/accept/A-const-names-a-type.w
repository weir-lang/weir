// corpus.md §5.K.4 A-const-names-a-type ✅ W-Name `const` declares a value only where an item starts: in a type it is the struct of that name, and the word after it no `const`

//~ OUTCOME value 12
// `portable` and `within` after the type `const` are a `fn` type's own words; the parameters of those names below are values.
struct const: forget copy { x: Int }
fn h(g: fn() -> const portable) -> Int { 1 }
fn k(g: fn() -> const within ground {}) -> Int { 2 }
fn lend(v: &const) -> &{v} const { v }
fn f(portable: Int, within: Int) -> Int { portable +% within }
pub const N: Int = 4;
fn main() -> Int { let c = const { x: 5 }; let v = lend(&c); f(3, N) +% v.x }
