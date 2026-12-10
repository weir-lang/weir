// corpus.md §5.S.2 A-loan-received-fn-byval-mm-read-first ✅ value 0: R-loan-received-fn-byval-mm's neighbour, `**v` read before the write (decision 7130)
// `v` is dead at the write. Value 0.
//~ OUTCOME value 0
struct S: forget { r: &mut &mut Int }
fn f(x: S) -> Int {
    let v = &*x.r;
    let k = **v;
    **x.r = 5;
    k
}
fn main() -> Int {
    let n = 0;
    let m = &mut n;
    f(S { r: &mut m })
}
