// corpus.md §5.W.1 R-fact-lock-payload-write ❌ R-EntryFact: a lock's callback writes `b.p` through the `&mut` its payload holds, so no fact learnt of `b.p` before the lock stands after it: written in the callback, by what it calls, in a closure called by name (R-OverflowFact clause 9; decision 16740)
// The callback's write landed on the stand-in made for the payload's `&mut`, which no term of the code around it reads. Unchecked, the fact monitor fires.
//~ ERROR R-EntryFact @15
//~ ERROR R-EntryFact @19
//~ ERROR R-EntryFact @23
//~ UNCHECKED violation fact
struct B: forget { p: Int, q: Int }
fn need(n: Int) -> Int requires n < 4 { n }
fn set(y: &mut &mut Int) -> Unit { **y = 5 }
fn a[lk: Lock](b: &mut B) -> Int {
    let z = 1;
    let c = mutex<&mut Int>(&mut z);
    lk.with_lock(&c, |y: &mut &mut Int| -> Unit { *y = &mut (*b).p });
    if (*b).p < 4 {
        lk.with_lock(&c, |y: &mut &mut Int| -> Unit { **y = 5 }); need((*b).p)
    } else { 0 }
}
fn c[lk: Lock](b: &mut B) -> Int {
    let c = mutex<&mut Int>(&mut (*b).p); if (*b).p < 4 { lk.with_lock(&c, |y: &mut &mut Int| -> Unit { set(y) }); need((*b).p) } else { 0 }
}
fn d[lk: Lock](b: &mut B) -> Int {
    let c = mutex<&mut Int>(&mut (*b).p);
    if (*b).p < 4 { let f = || -> Unit { lk.with_lock(&c, |y: &mut &mut Int| -> Unit { **y = 5 }) }; f(); need((*b).p) } else { 0 }
}
fn main[lk: Lock]() -> Int { let b = B { p: 2, q: 3 }; a[lk](&mut b) +% c[lk](&mut b) +% d[lk](&mut b) }
