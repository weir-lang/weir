// corpus.md §5.K.207 R-bound-callback-given-a-moving-capability ❌ R-Bound: a function holds `p`, which stays on its thread, while it calls its callback, which it gives `io`: `io: any` is asked
// The callback may suspend by all it is given (R-Call clause 3).
//~ ERROR R-Bound @8
//~ UNCHECKED violation migration
struct SP: forget affine { n: Int }
fn call[io: Io](f: fn[i: Io]() -> Unit) -> Unit { let p = SP { n: 3 }; f[io](); let q = p.n; () }
fn main() -> Int {
    with io = WorkStealing { call[io](fn[j: Io] || -> Unit { j.readable(); () }) };
    1
}
