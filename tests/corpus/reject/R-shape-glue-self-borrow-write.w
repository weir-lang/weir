// corpus.md §5.T R-shape-glue-self-borrow-write ❌ R-Loan
// Drop glue borrows `self` whole (`q = &mut self`) and writes `q.e` under a payload borrow of `self.e`: the whole borrow depends on `self`'s storage, the node the variant hangs on (decision 318).
//~ ERROR R-Loan @9
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Str), Empty }
struct S: destruct { e: Opt } drop {
    let q = &mut self;
    match &mut self.e {
        Full(p) => { q.e = Empty; event(*p) },
        Empty => (),
    }
}
fn main() -> Int {
    let s = S { e: Full("x") };
    destroy s;
    0
}
