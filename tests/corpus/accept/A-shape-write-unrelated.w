// corpus.md §5.T A-shape-write-unrelated ✅ Writes to another enum, to the payload, and to an unrelated `&mut` parameter leave a payload borrow live
//~ OUTCOME value 5
enum Opt: forget copy { Full(Int), Empty }
fn inc(n: &mut Int) -> Unit { *n = *n +% 1 }
fn f(x: &mut Opt, k: &mut Int) -> Int {
    match &mut *x {
        Full(p) => { *k = 0; inc(p); *p },
        Empty => 0,
    }
}
fn main() -> Int {
    let e = Full(3);
    let other = Full(1);
    let k = 9;
    let g = || -> Unit { other = Empty };
    match &mut e {
        Full(p) => { other = Empty; g(); *p = *p +% 1; () },
        Empty => (),
    };
    f(&mut e, &mut k)
}
