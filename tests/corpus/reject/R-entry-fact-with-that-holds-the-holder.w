// corpus.md §5.K.208 R-entry-fact-with-that-holds-the-holder ❌ R-EntryFact: a `with` is opened with a reborrow through a field of `h`, and the fact is about a field beside it
// Found by breaking the self-hosted check: with a mutant of `lends_at` (prove.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-EntryFact @11
//~ UNCHECKED outcome
fn need(x: Int) -> Int requires x < 10 { x }
struct H: forget { r: &mut Int, n: Int }
effect E { tail op go() -> Unit; }
handler W(mut p: &mut Int) for E { tail go() { *self.p = 99; } }
fn main() -> Int {
    let x = 3;
    let h = H { r: &mut x, n: 1 }; if h.n < 10 { with e = W(&mut *h.r) { e.go(); need(h.n) } } else { 0 }
}
