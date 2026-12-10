// corpus.md §5.V A-generic-handler-struct-arg ✅ W-Name
// R-generic-param-named-like-type's neighbour: inside a generic `g<Q>`, a handler for `E<P>` (the struct) keeps `P` the struct, since no parameter is spelled `P` (value 3).
//~ OUTCOME value 3
struct P: forget copy { a: Int, b: Int }
effect E<T: copy> { tail op get() -> T; }
handler H for E<P> { tail get() { P { a: 1, b: 2 } } }
fn g<Q: copy>(q: Q) -> Int { with c = H { c.get().b } }
fn main() -> Int { g<Int>(0) +% 1 }
