// corpus.md §5.K.156 A-finally-replace-owned-field ✅ R-Store: A-glue-replace-owned-field in a handler's `finally`, which owns `self` as drop glue does: `replace` of a field holding a borrow (value 0, trace `q`)
// Decision 1590: `finally`'s non-copy fields are nodes of their own too (`own_self_fields`); base R-Store @9.
//~ OUTCOME value 0
//~ TRACE q
struct Q: destruct { r: &mut Int } drop { event("q") }
effect E { tail op go() -> Int; }
handler H(mut t: Option<Q>) for E {
    tail go() { 0 }
    finally { let t = replace(&mut self.t, None<Q>()); destroy t; let u = self.t; destroy u }
}
fn main() -> Int { let x = 1; with h = H(Some<Q>(Q { r: &mut x })) { h.go() } }
