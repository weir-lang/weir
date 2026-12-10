// corpus.md §5.W.29 A-unused-cap-destroy-use ✅ R-UnusedCap clause 1: a capability named in `destroy[c]` is used, though the value destroyed has no glue that draws from it (decision 648)
// `kill`'s `fr` is the pool nested glue would draw from; `P` has none, as in A-destroy-caps-no-drop, and an instance keeps its generic form's verdict. Value `()`.
//~ OUTCOME value ()
struct P: destruct { x: Int }
fn kill[fr: Free](p: P) -> Unit { destroy[fr] p }
fn main[fr: Free]() -> Unit { kill[fr](P { x: 1 }) }
//| struct P { x: Int }
//| fn kill(p: P) with fr: Free {
//|     destroy[fr] p
//| }
//| fn main() with fr: Free {
//|     kill(P { x: 1 })
//| }
