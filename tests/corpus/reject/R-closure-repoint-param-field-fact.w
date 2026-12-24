// corpus.md §5.K.34 R-closure-repoint-param-field-fact ❌ R-EntryFact: as R-closure-repoint-fact, the place a field of a parameter's referent and the write under a lock
//~ ERROR R-EntryFact @12
// The capture may have been given a place of a parameter's referent (W-ClosureBorrow clause 7).
//~ UNCHECKED violation fact
struct B: forget { p: Int, q: Int }
fn ap(f: fn() -> Int) -> Int { f() }
fn need(n: Int) -> Int requires n < 4 { n }
fn go[lk: Lock](b: &mut B) -> Int {
    let a = 1; let c = mutex<&mut Int>(&mut a);
    let f = || -> Int {
        if (*b).p < 4 { lk.with_lock(&c, |y: &mut &mut Int| -> Unit { **y = 5 });
            need((*b).p) } else { 0 } };
    lk.with_lock(&c, |y: &mut &mut Int| -> Unit { *y = &mut (*b).p });
    ap(f)
}
fn main[lk: Lock]() -> Int { let b = B { p: 2, q: 3 }; go[lk](&mut b) }
