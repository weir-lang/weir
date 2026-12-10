// corpus.md §5.S.2 A-loan-received-glue-mut-struct-read-first ✅ value 5: R-loan-received-glue-mut-struct's neighbour, `**y` read before the write (decision 7130)
// `y` is dead at the write. Value 5.
//~ OUTCOME value 5
struct S2: forget { r: &mut Int }
struct S: destruct { h: &mut S2 } drop {
    let y = &(*self.h).r;
    let z = **y;
    *(*self.h).r = 5;
}
fn main() -> Int {
    let n = 0;
    let s2 = S2 { r: &mut n };
    let s = S { h: &mut s2 };
    destroy s;
    n
}
