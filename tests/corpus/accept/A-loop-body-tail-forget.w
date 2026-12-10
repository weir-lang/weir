// corpus.md §5.O.1 A-loop-body-tail-forget ✅ R-Linear, W-ExplicitDrop

// A loop body whose value is a `forget` struct (`P { x: i }`) owes nothing; the loop ends by an abort to a `Catch` on its third iteration (value 0). A `loop` body whose value is a `forget` struct drops it every iteration; it owes nothing.
//~ OUTCOME value 0
struct P: forget { x: Int }
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn main() -> Int {
    with t = Catch {
        let i = 0;
        loop { i = i +% 1; if i == 3 { t.throw("stop") } else { P { x: i } } }
    }
}
