// corpus.md §5.L.5 A-with-body-never ✅ W-Type

// A `with` body that always throws takes its type from the `raise` clause (`Int`, then a struct): `!` joins with any type.
//~ OUTCOME value 2
handler C for Throw { raise throw(m: Str) { 0 } }
struct G: forget { v: Int }
handler D for Throw { raise throw(m: Str) { G { v: 2 } } }
fn main() -> Int {
    let a = with t = C { t.throw("x") };
    let g = with t = D { t.throw("y") };
    a +% g.v
}
//| let a = with t = C { t.throw("x") };
