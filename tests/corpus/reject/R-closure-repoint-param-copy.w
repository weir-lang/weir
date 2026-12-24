// corpus.md §5.K.34 R-closure-repoint-param-copy ❌ R-EntryFact: as R-closure-repoint-param-field-fact, the place taken through a copy of the parameter
//~ ERROR R-EntryFact @12
// A copy of a received `&mut` lends its storage under another name, so all of that storage stands for the place (W-ClosureBorrow clause 7).
//~ UNCHECKED violation fact
struct B: forget { p: Int, q: Int }
fn ap(f: fn() -> Int) -> Int { f() }
fn need(n: Int) -> Int requires n < 4 { n }
fn go[lk: Lock](b: &mut B) -> Int {
    let a = 1; let c = mutex<&mut Int>(&mut a);
    let f = || -> Int {
        if (*b).p < 4 { lk.with_lock(&c, |y: &mut &mut Int| -> Unit { **y = 5 });
            need((*b).p) } else { 0 } };
    let d = b;
    lk.with_lock(&c, |y: &mut &mut Int| -> Unit { *y = &mut (*d).p });
    ap(f)
}
fn main[lk: Lock]() -> Int { let b = B { p: 2, q: 3 }; go[lk](&mut b) }
