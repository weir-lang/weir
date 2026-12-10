// corpus.md §5.W.29 A-unused-cap-drops ✅ R-UnusedCap clause 3: a capability a type parameter's `drops {…}` bound names is needed by the signature, though the body hands the value back undestroyed
// `pass` returns `x`, so its body destroys nothing; `drops {fr}` still says which capability a destruction of a `T` there would take. Value `()`.
//~ OUTCOME value ()
struct P: destruct { x: Int }
fn pass<T: drops {fr}>[fr: Free](x: T) -> T { x }
fn main[fr: Free]() -> Unit { let p = pass<P>[fr](P { x: 1 }); destroy[fr] p }
//| struct P { x: Int }
//| fn pass<T: drops {Free}>(x: T) -> T with Free {
//|     x
//| }
//| fn main() with Free {
//|     let p = pass(P { x: 1 });
//|     destroy p
//| }
