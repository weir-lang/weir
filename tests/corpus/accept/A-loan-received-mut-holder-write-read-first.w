// corpus.md §5.S.2 A-loan-received-mut-holder-write-read-first ✅ value 5: R-loan-received-mut-holder-write's neighbour, the reborrow kept out of the holder and read before the write (decision 7199)
// The write through `t.m` ends `w`'s loan, which `t` does not hold and nothing uses after it. Stored in `t` (`t.a = w`), the loan is `t`'s and the write is R-Loan at its own use of `t`, as in Rust. Value 0 + 5.
//~ OUTCOME value 5
struct S: forget { a: &Int, m: &mut Int }
fn g(m: &mut Int) -> Int {
    let k = 1;
    let t = S { a: &k, m: m };
    let w = &*t.m;
    let x = *w;
    *t.m = 5;
    x +% *t.m
}
fn main() -> Int {
    let n = 0;
    g(&mut n)
}
