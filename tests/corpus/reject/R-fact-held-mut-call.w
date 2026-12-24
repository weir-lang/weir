// corpus.md §5.K.30 R-fact-held-mut-call ❌ R-EntryFact: a call handed `&mut c` writes `(*b).p` through the `&mut` that `c` holds, taken before the fact was learned
// A call writes what the `&mut`s its operand's place holds point to (R-OverflowFact clause 9; decision 15835).
//~ ERROR R-EntryFact @10
//~ UNCHECKED violation fact
struct B: forget { p: Int, q: Int }
fn need(n: Int) -> Int requires n < 4 { n }
fn put(c: &mut &mut Int) -> Unit { **c = 5 }
fn go(b: &mut B) -> Int {
    let c = &mut (*b).p;
    if (*b).p < 4 { put(&mut c); need((*b).p) } else { 0 }
}
fn main() -> Int { let b = B { p: 2, q: 3 }; go(&mut b) }
