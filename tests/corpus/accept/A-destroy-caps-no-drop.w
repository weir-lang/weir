// corpus.md §5.K.4 A-destroy-caps-no-drop ✅ `destroy[fr] p` of a type with no destructor of its own: the capabilities are the pool its nested glue draws from
// Was R-destroy-caps-no-drop (W-Arity). `P` has no destructor, so `fr` is the pool nested glue would draw from, here unused, as for `destroy[fr] q` of `q: Q<T>` with `T: drops {fr}` instantiated at `T = Int`: an instance keeps the verdict of its generic form (decision 648). Value `()`.
//~ OUTCOME value ()
struct P: destruct { x: Int }
fn main[fr: Free]() -> Unit { let p = P { x: 1 }; destroy[fr] p }
//| fn main[fr: Free]() -> Unit { let p = P { x: 1 }; destroy[fr] p }
