// corpus.md §5.K.208 R-entry-fact-field-that-may-hold-the-place ❌ R-EntryFact: `h.r` is given a borrow of `y` or of `x`, and is written before the fact about `x` is needed
// Found by breaking the self-hosted check: with a mutant of `block_to` (expr.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
fn need(x: Int) -> Int requires x < 10 { x }
struct H: forget { r: &mut Int, n: Int }
fn main() -> Int {
    let x = 3;
    let z = 1; let y = 2; let h = H { r: &mut z, n: 1 }; if x < 10 { h.r = if y < 1 { &mut y } else { &mut x }; *h.r = 99; need(x) } else { 0 }
}
