// corpus.md §5.S.2 A-loan-received-glue-mm-read-only ✅ value 3: R-loan-received-glue-mm's neighbour, the field's `&mut` chain only read (decision 7130)
// Reading `**self.r` under `v`'s loan ends nothing. Value 3.
//~ OUTCOME value 3
struct S: destruct { r: &mut &mut Int } drop {
    let v = &*self.r;
    let a = **self.r;
    let z = **v +% a;
}
fn main() -> Int {
    let n = 3;
    let m = &mut n;
    let s = S { r: &mut m };
    destroy s;
    n
}
