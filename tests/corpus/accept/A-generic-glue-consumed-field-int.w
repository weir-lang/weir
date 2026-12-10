// corpus.md §5.V A-generic-glue-consumed-field-int ✅ value 1: R-generic-glue-linear-arg-consumed-field at `Int`: an instance whose arguments are at most `destruct` runs the glue, which consumes the field linear whatever the arguments
// (decision 7327) `S<Int>` is `destruct`: `f: P<Int>` is consumed by the glue (R-Kinds clause 4), which takes it apart, discards `l` and destroys `t: Int`.
//~ OUTCOME value 1
//~ TRACE glue
struct L: linear { v: Int }
struct P<T: linear>: linear { l: L, t: T }
struct S<T: linear>: destruct { f: P<T> } drop {
    let p = self.f;
    match p { P(l, t) => { discard l; destroy t; event("glue") } }
}
fn main() -> Int {
    let s = S<Int> { f: P<Int> { l: L { v: 1 }, t: 2 } };
    destroy s;
    1
}
