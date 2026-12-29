// corpus.md §5.K.208 A-entry-fact-field-stored-into-another-place ✅ R-EntryFact: `h.r` is given a borrow of `z` and written, and the fact is about `x` (value 3)
// Found by breaking the self-hosted check: with a mutant of `stores` (lent.weir) it told otherwise, and no case of a bounded pass showed it.
//~ OUTCOME value 3
fn need(x: Int) -> Int requires x < 10 { x }
struct H: forget { r: &mut Int, n: Int }
fn main() -> Int {
    let x = 3;
    let z = 1; let h = H { r: &mut z, n: 1 }; if x < 10 { h.r = &mut z; *h.r = 99; need(x) } else { 0 }
}
