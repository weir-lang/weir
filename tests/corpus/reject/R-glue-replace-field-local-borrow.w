// corpus.md §5.K.156 R-glue-replace-field-local-borrow ❌ R-Store, R-Escape: A-glue-replace-owned-field's neighbour: the glue puts a borrow of its local `x` into the field it took the value out of, which outlives the glue's body
// Decision 1590: the field's own node is what the `&mut` points to, so it is no borrow stored into `self`; what the call hands besides, `&mut x`, still is (base: R-Store @7 too, the first `replace`).
//~ ERROR R-Store @10
//~ ERROR R-Escape @10
struct Q: destruct { r: &mut Int } drop { event("q") }
struct W: destruct { t: Option<Q> } drop {
    let t = replace(&mut self.t, None<Q>());
    destroy t;
    let x = 5;
    let old = replace(&mut self.t, Some<Q>(Q { r: &mut x }));
    destroy old;
}
fn main() -> Int { 1 }
