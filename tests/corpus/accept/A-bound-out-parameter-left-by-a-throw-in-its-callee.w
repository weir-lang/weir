// corpus.md §5.K.208 A-bound-out-parameter-left-by-a-throw-in-its-callee ✅ R-Bound: `init` sets one field of its `&out` parameter and throws, so what `d` holds by then has no destructor to run (unwind "m")
// Found by breaking the self-hosted check: with a mutant of `fields_release` (flow.weir) it told otherwise, and no case of a bounded pass showed it.
//~ OUTCOME unwind "m"
struct G: destruct {}
struct D: destruct { x: Int, g: G,}
fn init[t: Throw](p: &out D) -> Unit { p.x = 1; t.throw("m") ;}
fn main[t: Throw]() -> Int { let d: D = uninit; init[t](&mut d); 0}
