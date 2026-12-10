// corpus.md §5.S.2 A-loan-received-fn-mmm-read-only ✅ value 4: R-loan-received-fn-mmm's neighbour, the `&mut` chain only read (decision 7130)
// Reading `***x` under `v`'s loan of `**x` ends nothing. Value 4.
//~ OUTCOME value 4
fn f(x: &mut &mut &mut Int) -> Int {
    let v = &**x;
    let a = ***x;
    a +% **v
}
fn main() -> Int {
    let n = 2;
    let m = &mut n;
    let mm = &mut m;
    f(&mut mm)
}
