// corpus.md §5.W.1 R-fact-lock-callback-parameter ❌ R-EntryFact: a lock given a callback parameter writes what its payload points to, for no body here says otherwise, so no fact learnt of `b.p` before the lock stands after it: an `&mut` payload, and a struct holding one (R-OverflowFact clause 9; decision 16740)
// The lock forgot what its instance writes alone. Unchecked, the fact monitor fires.
//~ ERROR R-EntryFact @11
//~ ERROR R-EntryFact @15
//~ UNCHECKED violation fact
struct B: forget { p: Int, q: Int }
struct H: forget { w: &mut Int, n: Int }
fn need(n: Int) -> Int requires n < 4 { n }
fn a[lk: Lock](b: &mut B, g: fn(&mut &mut Int) -> Unit) -> Int {
    let c = mutex<&mut Int>(&mut (*b).p);
    if (*b).p < 4 { lk.with_lock(&c, g); need((*b).p) } else { 0 }
}
fn d[lk: Lock](b: &mut B, g: fn(&mut H) -> Unit) -> Int {
    let c = mutex<H>(H { w: &mut (*b).p, n: 1 });
    if (*b).p < 4 { lk.with_lock(&c, g); need((*b).p) } else { 0 }
}
fn main[lk: Lock]() -> Int {
    let b = B { p: 2, q: 3 };
    a[lk](&mut b, |y: &mut &mut Int| -> Unit { **y = 5 }) +% d[lk](&mut b, |y: &mut H| -> Unit { *y.w = 5 })
}
