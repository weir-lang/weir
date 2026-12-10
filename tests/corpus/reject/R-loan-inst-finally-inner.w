// corpus.md §5.S.2 R-loan-inst-finally-inner ❌ R-Loan: `w = &n` in the body, taken while instance `h` holds `&mut n`, ends that `&mut`, so the `with`'s exit, whose `finally` writes through `self.m`, uses an ended loan (decisions 6580, 7191)
// Until decision 7191 `w` was dead at the exit and the program was accepted. R-Loan clause 14 now holds both ways: no shared borrow of `n` is taken while the instance's `&mut n` lives, and the body cannot reborrow through the instance's state. A-loan-inst-finally-inner reads `n` directly instead.
//~ ERROR R-Loan @9
effect Bump { tail op bump() -> Unit; }
handler B(mut m: &mut Int) for Bump { tail bump() { () } finally { *self.m = 9 } }
fn main() -> Int {
    let n = 0;
    let v = 0;
    with h = B(&mut n) { let w = &n; v = *w; h.bump() };
    v
}
