// corpus.md §5.V R-effect-default-earlier-param ❌ W-Type
// `effect E<A, B = A>` used as `E<Int>` is `E<Int, Int>`: the default is the first argument, substituted, not the name `A` read wherever the key is used. Filled by name, `H<A>`'s clause returned its `A` and `f<A>[c: E<Int>]` returned `c.g()` as its own `A`, so `f<P>` read a `P` out of `5` (decision 244; ill-formed run).
//~ ERROR W-Type @7
//~ ERROR W-Type @9
//~ UNCHECKED ill-formed
effect E<A, B = A> { tail op g() -> B; }
handler H<A: copy>(d: A) for E<Int> { tail g() { self.d } }
struct P: forget copy { a: Int, b: Int }
fn f<A: copy>[c: E<Int>]() -> A { c.g() }
fn main() -> Int { with c = H<Int>(5) { let p = f<P>[c](); p.b } }
