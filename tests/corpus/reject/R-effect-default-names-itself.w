// corpus.md §5.V R-effect-default-names-itself ❌ W-Name
// A type parameter's default sees only the parameters before it: `effect E<T = T>` left `T` free, and filling it by name let `f<T>`'s own `T` capture it, so `f<P>` returned the handler's `Int` as a `P` (decision 244; ill-formed run).
//~ ERROR W-Name @5
//~ UNCHECKED ill-formed
effect E<T = T> { tail op g() -> T; }
handler H<T: copy>(d: T) for E { tail g() { self.d } }
struct P: forget copy { a: Int, b: Int }
fn f<T: copy>[c: E]() -> T { c.g() }
fn main() -> Int { with c = H<Int>(5) { let p = f<P>[c](); p.b } }
