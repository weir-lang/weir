// corpus.md §5.S.2 R-frozen-nested-array-field-written ❌ R-Loan: `a = &(*f).y` of an element of an array that is an array's element, `(*f).y` written, `a` read
// The neighbour of A-frozen-nested-array-sibling-field-written: the write of the field `a` freezes is seen below both arrays (decision 17164).
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
struct P: forget { x: Int, y: Int }
fn main() -> Int {
    let p = [[P { x: 1, y: 2 }]];
    let e = array_mut(&mut p, 0usize);
    let f = array_mut(&mut *e, 0usize);
    let a = &(*f).y;
    (*f).y = 5;
    *a
}
