// corpus.md §5.K.208 R-entry-fact-hand-over-that-may-be-written-through ❌ R-EntryFact: `h` is handed `&mut` to a function that sets the field a fact is about
// Found by breaking the self-hosted check: with a mutant of `written` (value.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-EntryFact @10
//~ UNCHECKED violation fact
fn need(x: Int) -> Int requires x < 10 { x }
struct H: forget { r: &mut Int, n: Int }
fn keeps(h: &mut H) -> Unit { h.n = 99; }
fn main() -> Int {
    let x = 3;
    let h = H { r: &mut x, n: 1 }; if h.n < 10 { keeps(&mut h); need(h.n) } else { 0 }
}
