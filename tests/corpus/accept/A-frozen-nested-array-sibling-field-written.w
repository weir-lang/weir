// corpus.md §5.S.2 A-frozen-nested-array-sibling-field-written ✅ value 2: `a = &(*f).y` of an element of an array that is an array's element, `(*f).x` written, `a` read: a write of another field is no write of what `a` freezes
// The neighbour of A-frozen-sibling-field-written below two arrays. The monitor recorded the elements of the outer array alone, so the inner one answered with its latest write anywhere, and the run was stopped (decision 17164, found by an hour of the mutator with its carriers).
//~ OUTCOME value 2
struct P: forget { x: Int, y: Int }
fn main() -> Int {
    let p = [[P { x: 1, y: 2 }]];
    let e = array_mut(&mut p, 0usize);
    let f = array_mut(&mut *e, 0usize);
    let a = &(*f).y;
    (*f).x = 5;
    *a
}
