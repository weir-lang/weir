// corpus.md §5.K.156 A-glue-replace-owned-field ✅ R-Store: drop glue takes a non-copy field out with `replace`, of a generic `Option<T>` or of an `Option<Q>` that holds a borrow, directly or through a function: the `&mut` points to the field's own storage, which no call can make hold a borrow of itself (trace `d, q, w`, value 1)
// Decision 1590: in drop glue (and `finally`) a non-copy field of `self` is a node of its own, which `&mut self.t` points to though its loan place is `self` with path `t`; a call's write-back stored that node into `self` (decision 664's handler storage), R-Store "a borrow of `self.t` into `self`" (base @7, @12). WalkOverflow's reproducer is `D`.
//~ OUTCOME value 1
//~ TRACE d, q, w
struct Q: destruct { r: &mut Int } drop { event("q") }
struct D<T>: destruct { t: Option<T> } drop {
    let t = replace(&mut self.t, None<T>());
    destroy t;
    event("d")
}
struct W: destruct { t: Option<Q> } drop {
    let t = take(&mut self.t);
    destroy t;
    event("w")
}
fn take(p: &mut Option<Q>) -> Option<Q> { replace(p, None<Q>()) }
fn main() -> Int {
    let x = 1;
    let d = D<Int> { t: Some<Int>(2) };
    destroy d;
    let w = W { t: Some<Q>(Q { r: &mut x }) };
    destroy w;
    x
}
