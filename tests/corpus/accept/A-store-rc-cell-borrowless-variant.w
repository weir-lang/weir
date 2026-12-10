// corpus.md §5.J A-store-rc-cell-borrowless-variant ✅ R-Store: a value of a type that can hold a borrow but holds none stored into an `Rc` cell (decision 11850; value 7)
// R-Store clause 2 refuses a store into an `Rc` cell only where the value carries a borrow: `N` borrows nothing, though `O` can.
//~ OUTCOME value 7
enum O: forget copy { N, S(&Int) }
struct P: forget { o: O }
fn main[al: Alloc]() -> Int {
    let k = 1;
    let c = rc[al](P { o: S(&k) });
    (*c).o = N;
    let v = match (*c).o { S(r) => *r, N => 7 };
    destroy c;
    v
}
