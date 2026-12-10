// corpus.md §5.W.4 R-shape-payload-result-write ❌ R-Loan: the caller's write to `o` ends a payload borrow returned to it
// Assigning `o` retires the caller's variant node that the borrow from `px` depends on; run unchecked, the read sees `None`.
//~ ERROR R-Loan @16
//~ UNCHECKED violation shape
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
    o = None<P>;
    *r +% 1
}
