// corpus.md §5.K.33 R-loan-rc-in-rc-replaced ❌ R-Loan: `s` borrows out of an `Rc` that an `Rc` holds, so it is of the place of the outermost, `c`, which is replaced and its old value destroyed
//~ ERROR R-Loan @10
//~ UNCHECKED violation object-liveness
struct P: forget { k: Int }
fn main[al: Alloc[heap]]() -> Int {
    let c = rc[al](rc[al](P { k: 1 }));
    let s = &(**c).k;
    let o = replace(&mut c, rc[al](rc[al](P { k: 7 })));
    destroy[al] o;
    let v = *s;
    destroy[al] c;
    v
}
