// corpus.md §5.K.184 A-store-referent-type-apart-payload ✅ R-Store clause 4: a payload borrow handed beside `p: &mut P`, of a type `P` cannot point to, leaves neither the payload's storage nor its variant behind `p`
// The variant node of `e` is held only where a borrow into `e` can be: `*p` kept it, and the write to `e` ended what `p` held (R-ShapeStable).
//~ OUTCOME value 5
struct P: forget { src: &Bool, n: Int }
enum E: forget { I(Int), N }
fn touch(p: &mut P, i: &Int) -> Unit { (*p).n = *i; }
fn go(p: &mut P) -> Int {
    let e = I(5);
    match &e { I(i) => touch(p, i), N => () };
    e = N;
    (*p).n
}
fn main() -> Int {
    let z = true;
    let p = P { src: &z, n: 0 };
    go(&mut p)
}
