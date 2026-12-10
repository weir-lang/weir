// corpus.md §5.S.6 R-rc-holder-auto-field-replaced ❌ R-Loan: `&c.k` reads the field through the `Rc` by auto-dereference and lends `c`, which `replace(&mut c, …)` ends (decision 7824)
// The field's auto-dereference passes the handle as `&(*c).k` does: the walk takes the `Rc` step of the field read (`rc_suffix`). Unchecked, object-liveness reports the read.
//~ ERROR R-Loan @11
//~ UNCHECKED violation object-liveness
struct P: forget { k: Int }
fn main[al: Alloc]() -> Int {
    let c = rc[al](P { k: 1 });
    let s = &c.k;
    let o = replace(&mut c, rc[al](P { k: 7 }));
    destroy[al] o;
    let v = *s;
    destroy[al] c;
    v
}
