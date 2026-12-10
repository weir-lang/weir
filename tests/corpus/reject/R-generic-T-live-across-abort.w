// corpus.md §5.V R-generic-T-live-across-abort ❌ W-ExplicitDrop
// An abstract `T` owes destruction (`owes` holds), so holding `x: T` live and unguarded across an abort edge to a local `Catch` handler is W-ExplicitDrop (explicit-drop monitor when instantiated at `G`).
//~ ERROR W-ExplicitDrop @8
//~ UNCHECKED violation explicit-drop
struct G: destruct { n: Int } drop { event("drop") }
handler Catch for Throw { raise throw(m: Str) { () } }
fn step<T: drops {}>(x: T) -> Unit {
    with t = Catch { if true { t.throw("boom") } else { destroy x } }
}
fn main() -> Unit { step<G>(G { n: 1 }) }
