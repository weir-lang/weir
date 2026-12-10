// corpus.md §5.S.2 A-loan-received-glue-mut-read-first ✅ value 5: R-loan-received-glue-mut's neighbour, `**y` read before the write (decision 7130)
// `y` is dead at the write; `n` is 5 after the drop. Value 5.
//~ OUTCOME value 5
struct S: destruct { r: &mut Int } drop {
    let y = &self.r;
    let z = **y;
    *self.r = 5;
}
fn main() -> Int {
    let n = 0;
    let s = S { r: &mut n };
    destroy s;
    n
}
