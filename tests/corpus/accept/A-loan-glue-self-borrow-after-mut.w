// corpus.md §5.S.2 A-loan-glue-self-borrow-after-mut ✅ value 5: R-loan-glue-self-borrow-ends-mut's neighbour, `&self` taken in drop glue after the last use of `m = &mut *self.r` (decision 7352)
// `&self`'s loan behind the `&mut`s `self` holds ends `m`, which nothing uses after; the read through `&self` sees the write. Value 5.
//~ OUTCOME value 5
struct S: destruct { r: &mut Int } drop {
    let m = &mut *self.r;
    *m = 5;
    let y = &self;
    let z = *(*y).r;
}
fn main() -> Int {
    let n = 0;
    let s = S { r: &mut n };
    destroy s;
    n
}
