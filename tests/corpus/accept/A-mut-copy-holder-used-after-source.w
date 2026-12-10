// corpus.md §5.S.7 A-mut-copy-holder-used-after-source ✅ value 7: a `copy` struct holding an `&mut` is copied and written through the copy, then the original is used after the copy's last use (decision 7940)
// The holder's copy reborrows what `s.m` points to; the write through `s.m` after the copy's last use ends a dead loan.
//~ OUTCOME value 7
struct S: forget copy { m: &mut Int }
fn main() -> Int {
    let n = 1;
    let s = S { m: &mut n };
    let t = s;
    *t.m = 3;
    *s.m = *s.m +% 4;
    *s.m
}
