// corpus.md §5.T R-shape-position-write-payload-call ❌ R-Loan: a call hands back a borrow into the payload of a holder's `Option<Node>` field, which a write then sets to `None`
// `r: &Int` may borrow into the shapes of the written `Option<Node>` place (an `Int` lies in its `Node` payload), so the write retires its variant node for `r`, besides ending the loan `r` holds of `it` (R-Loan) (decision 9980's neighbour).
//~ ERROR R-Loan @18
//~ UNCHECKED violation shape
struct Node: forget { val: Int, next: Option<usize> }
struct Iter: forget { src: &Int, cur: Option<Node> }
fn val_of(it: &Iter) -> &{it} Int {
    match &it.cur {
        Some(c) => &c.val,
        None => it.src,
    }
}
fn main() -> Int {
    let z = 1;
    let it = Iter { src: &z, cur: Some<Node>(Node { val: 5, next: None<usize>() }) };
    let r = val_of(&it);
    it.cur = None<Node>();
    *r
}
