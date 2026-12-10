// corpus.md §5.V A-tparam-named-like-struct-effect-key ✅ W-Name
// `f<P>` beside `struct P`: in `f` the key `Sink<P>` is `Sink<f's P>`, which `f<Int>` instantiates as `Sink<Int>`, while `h`'s `Sink<P>` is the struct's; the checker, the interpreter and native lowering all read a written type name as the innermost type parameter first, so the program runs `IS` then `PS` (decision 3793; W-Name banned the spelling from decision 244 on).
//~ OUTCOME value 0
//~ TRACE int, p
effect Sink<T> { tail op put(x: T) -> Unit; }
struct P: forget { x: Int }
handler PS for Sink<P> { tail put(x: P) { event("p") } }
handler IS for Sink<Int> { tail put(x: Int) { event("int") } }
fn h[s: Sink<P>](v: P) -> Unit { s.put(v) }
fn f<P: copy>[s: Sink<P>](y: P) -> Unit { s.put(y) }
fn main() -> Int {
    with a = PS { with b = IS { f<Int>[b](1); h[a](P { x: 1 }) } };
    0
}
