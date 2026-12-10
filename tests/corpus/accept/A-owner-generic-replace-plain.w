// corpus.md §5.O.3 A-owner-generic-replace-plain ✅ R-Owner: a generic callee that overwrites its `T` in place, forwarded through another, at a type that is no owner (value 3)
// `rep` and `fwd` both overwrite values of their `T` in place (decision 673); only an instance with a region owner is R-Owner.
//~ OUTCOME value 3
struct P: forget { x: Int }
fn rep<T>(x: &mut T, v: T) -> T { replace(x, v) }
fn fwd<U>(x: &mut U, v: U) -> U { rep<U>(x, v) }
fn main() -> Int {
    let p = P { x: 1 };
    let o = fwd<P>(&mut p, P { x: 2 });
    p.x +% o.x
}
