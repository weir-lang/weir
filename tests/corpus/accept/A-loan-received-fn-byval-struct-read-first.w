// corpus.md §5.S.2 A-loan-received-fn-byval-struct-read-first ✅ value 0: R-loan-received-fn-byval-struct's neighbour, `**y` read before the write (decision 7130)
// `y` is dead at the write. Value 0.
//~ OUTCOME value 0
struct S2: forget { r: &mut Int }
struct S: forget { h: &mut S2 }
fn f(x: S) -> Int {
    let y = &(*x.h).r;
    let k = **y;
    *(*x.h).r = 5;
    k
}
fn main() -> Int {
    let n = 0;
    let s2 = S2 { r: &mut n };
    f(S { h: &mut s2 })
}
//| struct S2: forget { r: &mut Int }
//| struct S: forget { h: &mut S2 }
//| fn f(x: S) -> Int {
//|     let y = &x.h.r;
//|     let k = **y;
//|     *x.h.r = 5;
//|     k
//| }
//| fn main() -> Int {
//|     let n = 0;
//|     let s2 = S2 { r: &mut n };
//|     f(S { h: &mut s2 })
//| }
