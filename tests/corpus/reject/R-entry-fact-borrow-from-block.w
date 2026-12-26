// corpus.md §5.W.3 R-entry-fact-borrow-from-block ❌ R-EntryFact: the `&mut` that a block answers is written by whoever takes it
//~ ERROR R-EntryFact @10
//~ UNCHECKED violation fact
fn need(x: Int) -> Int requires x < 10 { x }
fn main() -> Int {
    let x = 3;
    if x < 10 {
        let q = { let k = 1; &mut x };
        *q = 99;
        need(x)
    } else { 0 }
}
