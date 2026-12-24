// corpus.md §5.V R-shape-fields-meet ❌ R-Loan: A-shape-fields-apart's neighbour: the write is of the field borrowed from, whole or through a callee, or of what encloses both
//~ ERROR R-Loan @11
//~ ERROR R-Loan @14
//~ ERROR R-Loan @17
//~ UNCHECKED violation shape
enum O: forget { N, S(Int) }
struct W: forget { o: O, e: O, n: Int }
fn mk() -> W { W { o: S(3), e: S(4), n: 0 } }
fn clear(o: &mut O) -> Unit { *o = N; }
fn own(w: &mut W) -> Int {
    match &(*w).o { N => 0, S(x) => { (*w).o = N; *x } }
}
fn callee(w: &mut W) -> Int {
    match &(*w).o { N => 0, S(x) => { clear(&mut (*w).o); *x } }
}
fn whole(w: &mut W) -> Int {
    match &(*w).o { N => 0, S(x) => { *w = mk(); *x } }
}
fn main() -> Int { let w = mk(); let v = mk(); let u = mk(); own(&mut w) +% callee(&mut v) +% whole(&mut u) }
