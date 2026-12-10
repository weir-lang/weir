// corpus.md §5.S.2 A-loan-received-fn-mm-struct-read-first ✅ value 0: R-loan-received-fn-mm-struct's neighbour, `**y` read before the write (decision 7130)
// `y` is dead at the write. Value 0.
//~ OUTCOME value 0
struct S2: forget { r: &mut Int }
fn f(x: &mut &mut S2) -> Int {
    let y = &(**x).r;
    let k = **y;
    *(**x).r = 5;
    k
}
fn main() -> Int {
    let n = 0;
    let s2 = S2 { r: &mut n };
    let m = &mut s2;
    f(&mut m)
}
//| struct S2: forget { r: &mut Int }
//| fn f(x: &mut &mut S2) -> Int {
//|     let y = &x.r;
//|     let k = **y;
//|     *x.r = 5;
//|     k
//| }
//| fn main() -> Int {
//|     let n = 0;
//|     let s2 = S2 { r: &mut n };
//|     let m = &mut s2;
//|     f(&mut m)
//| }
