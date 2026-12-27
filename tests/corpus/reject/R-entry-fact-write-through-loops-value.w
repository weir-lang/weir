// corpus.md §5.W.3 R-entry-fact-write-through-loops-value ❌ R-EntryFact: a borrow that a loop's `break` answers writes what it was taken of
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
struct B: forget { p: Int, q: Int }
fn need(n: Int) -> Int requires n < 4 { n }
fn put(c: &mut &mut Int) -> Unit { **c = 5 }
fn go(b: &mut B) -> Int {
    let c = loop { break &mut (*b).p };
    if (*b).p < 4 { put(&mut c); need((*b).p) } else { 0 }
}
fn main() -> Int { let b = B { p: 2, q: 3 }; go(&mut b) }
