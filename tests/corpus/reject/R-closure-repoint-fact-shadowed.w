// corpus.md §5.K.34 R-closure-repoint-fact-shadowed ❌ R-EntryFact: the local a capture is pointed at again is bound a second time after it
//~ ERROR R-EntryFact @12
//~ UNCHECKED violation fact
fn ap(f: fn() -> Int) -> Int { f() }
fn need(n: Int) -> Int requires n < 10 { n }
fn main() -> Int {
    let a = 1;
    let b = 2;
    let r = &mut a;
    let f = || -> Int { if b < 10 {
        *r = 100;
        need(b)
    } else { 0 } };
    r = &mut b;
    let b = 2;
    ap(f)
}
