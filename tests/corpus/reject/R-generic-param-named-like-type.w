// corpus.md §5.V R-generic-param-named-like-type ❌ W-Type
// A type parameter spelled like a struct: inside `g<P>` a written `P` is the parameter, and the handler's `E<P>` names the struct, so `c.get()` is a struct `P`, not `g`'s `P` (W-Type; typed effect instances, decision 265). Decision 244 found effect keys spelled by name reading `E<P>` as `E<g's P>`, so `g<Int>` returned a `P` as an `Int` (ill-formed run unchecked), and banned the spelling (W-Name); keys are types since 265, and decision 3793 lifts the ban.
//~ ERROR W-Type @8
//~ UNCHECKED ill-formed
struct P: forget copy { a: Int, b: Int }
effect E<T: copy> { tail op get() -> T; }
handler H for E<P> { tail get() { P { a: 1, b: 2 } } }
fn g<P: copy>() -> P { with c = H { c.get() } }
fn main() -> Int { g<Int>() +% 1 }
