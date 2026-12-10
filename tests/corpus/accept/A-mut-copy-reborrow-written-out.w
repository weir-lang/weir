// corpus.md §5.S.7 A-mut-copy-reborrow-written-out ✅ value 6: the instance of R-mut-copy-let-then-arg built on the reborrow written out, `&mut *r`, used before `r` is written (decision 7940)
// The explicit reborrow and the copy take the same loan (R-Loan clause 14); here `p`'s last use comes before the write through `r`.
//~ OUTCOME value 6
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
fn g(r: &mut Int) -> Int {
    let v = with a = HS(&mut *r) { let p = a.peek(); *p };
    *r = 5;
    v +% *r
}
fn main() -> Int { let n = 1; g(&mut n) }
