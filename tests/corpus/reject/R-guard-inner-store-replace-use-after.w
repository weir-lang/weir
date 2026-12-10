// corpus.md §5.L.4 R-guard-inner-store-replace-use-after ❌ R-Loan
// An inner guard stores a borrow of `b.x` into the outer `r`; the outer guard then `replace`s `b` and destroys the old box, and `r` is read after the `Catch`. The inner guard's stores dropped the loan, never owned, so the outer guard's `replace` ended nothing `r` held (decision 709; found by mutation, `stmt-guard@move > consume-insert@destroy` on R-guard-replace-use-after).
//~ ERROR R-Loan @14
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[a: Alloc, f: Free]() -> Int {
    let b = new[a] P { x: 1 };
    let s = 0;
    let r = &s;
    with c = Catch {
        c.throw("x") on_abort { r = &b.x; } on_abort { let m = replace(&mut b, new[a] P { x: 2 }); destroy m; () };
    };
    let v = *r;
    destroy b;
    0
}
