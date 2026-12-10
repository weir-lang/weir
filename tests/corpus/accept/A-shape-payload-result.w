// corpus.md §5.W.4 A-shape-payload-result ✅ R-ShapeStable: a payload borrow leaves its function under a declared result origin
// `px` returns a borrow into `o`'s payload, declared `-> &{o} Int`: the caller ties it to its own variant node of `o`.
//~ OUTCOME value 5
struct P: forget copy { x: Int }
fn px[p: Panic](o: &Option<P>) -> &{o} Int {
    match &*o {
        Some(q) => &q.x,
        None => p.panic("none")
    }
}
fn main[p: Panic]() -> Int {
    let o = Some<P>(P { x: 4 });
    let r = px[p](&o);
    *r +% 1
}
