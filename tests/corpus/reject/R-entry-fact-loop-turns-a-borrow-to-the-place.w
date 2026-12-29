// corpus.md §5.K.208 R-entry-fact-loop-turns-a-borrow-to-the-place ❌ R-EntryFact: `r` is written at the head of a loop whose end makes it a borrow of `x`
// Found by breaking the self-hosted check: with a mutant of `bounded` (control.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
fn need(x: Int) -> Int requires x < 10 { x }
struct H: forget { r: &mut Int, n: Int }
fn main() -> Int {
    let x = 3;
    let z = 1; let r = &mut z; if x < 10 { for i in 0..2 { *r = 99; r = &mut x; }; need(x) } else { 0 }
}
