// corpus.md §5.V R-generic-glue-linear-arg-consumed-field ❌ R-Linear: an instance with a linear argument runs no glue, even when the argument sits only in a field the glue consumes
// (hole 7327, found by the instance matrix of `tests/metamorphic.rs`'s class) `S.f: P<T>` is linear whatever the arguments (`P` holds an `L`), so the glue consumes it (R-Kinds clause 4) and it added nothing to any instance: `S<L>` was `destruct`, and its glue, checked with `T` at most `destruct`, destroyed `t: L` (the monitor). The glue is checked with each type parameter at most `destruct`, so `S<L>` runs none and is linear (R-Kinds clause 5).
//~ ERROR R-Linear @13
//~ UNCHECKED violation linear
struct L: linear { v: Int }
struct P<T: linear>: linear { l: L, t: T }
struct S<T: linear>: destruct { f: P<T> } drop {
    let p = self.f;
    match p { P(l, t) => { discard l; destroy t } }
}
fn main() -> Int {
    let s = S<L> { f: P<L> { l: L { v: 1 }, t: L { v: 2 } } };
    destroy s;
    1
}
