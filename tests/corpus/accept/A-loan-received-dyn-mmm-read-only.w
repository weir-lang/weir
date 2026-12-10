// corpus.md §5.S.2 A-loan-received-dyn-mmm-read-only ✅ value 4: R-loan-received-dyn-mmm's neighbour, the `&mut` chain only read (decision 7130)
// Reading `***x` under `v`'s loan ends nothing. Value 4.
//~ OUTCOME value 4
fn main[al: Alloc]() -> Int {
    let n = 2;
    let m = &mut n;
    let mm = &mut m;
    let d = dyn[al] |x: &mut &mut &mut Int| -> Int {
        let v = &**x;
        ***x +% **v
    };
    let r = d(&mut mm);
    destroy[al] d;
    r
}
