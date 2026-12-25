// corpus.md §5.K.23 R-recover-borrow-into-error ❌ R-Escape, W-Name
// `q`'s type is `&` of an erroneous type, which may be any type: `p: &&Int` may borrow it, so `p` holds `q` when its block ends (`may_same`, decision 316; ill-formed run).
//~ ERROR W-Name @12
//~ ERROR R-Escape @13
//~ UNCHECKED ill-formed
fn f(p: &mut &&Int, q: &&Int) -> Unit { *p = q; }
fn main() -> Int {
    let x = 1;
    let r = &x;
    let p = &r;
    {
        let q = &nope;
        f(&mut p, &q);
    };
    **p
}
