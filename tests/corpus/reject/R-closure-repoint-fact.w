// corpus.md §5.K.34 R-closure-repoint-fact ❌ R-EntryFact: a handed-on closure uses a fact of `b` past a write through a capture re-pointed to `b`
//~ ERROR R-EntryFact @10
// No fact names in the body a place the capture may have been given `&mut` (W-ClosureBorrow clause 7), as none does once `&mut b` is taken.
//~ UNCHECKED violation fact
fn ap(f: fn() -> Int) -> Int { f() }
fn need(n: Int) -> Int requires n < 10 { n }
fn main() -> Int {
    let a = 1; let b = 2;
    let r = &mut a;
    let f = || -> Int { if b < 10 { *r = 100; need(b) } else { 0 } };
    r = &mut b;
    ap(f)
}
