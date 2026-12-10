// corpus.md §5.V A-generic-call-drops-forward ✅ R-DropRow
// Forwarding `x: T` where `T: drops {lg}` to `drop_lg<T>[lg](x)` where `U: drops {lg}`, or passing `Box[_] P` when `f: Free` serving `_` is supplied in `drops`, satisfies `check_targ_drops`.
//~ OUTCOME value ()
//~ TRACE lg
effect Lg { tail op log(m: Str) -> Unit; }
handler HLg for Lg { tail log(m: Str) { event(m) } }
struct P: forget { x: Int }
struct G: destruct { m: Str } drop[l: Lg] { l.log(self.m) }
struct TwoBoxes<T>: destruct { b: Box[home] P, v: T }
fn drop_lg<U: drops {lg}>[lg: Lg](x: U) -> Unit { destroy[lg] x }
fn fwd_ok<T: drops {lg}>[lg: Lg](x: T) -> Unit { drop_lg<T>[lg](x) }
fn drop_free<U: drops {f}>[f: Free](x: U) -> Unit { destroy[f] x }
fn destroy_with_free<T: drops {f}>[f: Free](x: T) -> Unit {
    destroy[f] x
}
fn in_pool[a: Alloc {alloc: tail}, f: Free {free: tail}]() -> Unit {
    let b = new[a] P { x: 1 };
    drop_free<Box[_] P>[f](b)
}
fn main() -> Unit {
    with lg = HLg { fwd_ok<G>[lg](G { m: "lg" }) }
}
