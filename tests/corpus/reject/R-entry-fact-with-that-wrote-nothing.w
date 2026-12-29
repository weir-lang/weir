// corpus.md §5.K.208 R-entry-fact-with-that-wrote-nothing ❌ R-EntryFact: `x` was lent `&mut` to a `with` that ended before the fact is needed
// Found by breaking the self-hosted check: with a mutant of `with_` (install.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-EntryFact @11
//~ UNCHECKED outcome
fn need(x: Int) -> Int requires x < 10 { x }
struct H: forget { r: &mut Int, n: Int }
effect E { tail op go() -> Unit; }
handler W(mut p: &mut Int) for E { tail go() { *self.p = 99; } }
fn main() -> Int {
    let x = 3;
    if x < 10 { with e = W(&mut x) { () }; need(x) } else { 0 }
}
