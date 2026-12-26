// corpus.md §5.W.3 R-entry-fact-payload-borrow-written ❌ R-EntryFact: the `&mut` in a payload is written where a `match` binds it
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
fn need(x: Int) -> Int requires x < 10 { x }
fn main() -> Int {
    let x = 3;
    if x < 10 {
        { let o = Some<&mut Int>(&mut x); match o { Some(z) => { *z = 99 }, None => () } };
        need(x)
    } else { 0 }
}
