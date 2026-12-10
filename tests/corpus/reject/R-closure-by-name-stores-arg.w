// corpus.md §5.L.4 R-closure-by-name-stores-arg ❌ R-Escape: a closure called by name may store one argument through another, as its body run at the call does; only a callback's or `dyn` box's call runs no write-back
// The boundary of decision 1021: `g(&mut r, &y)` stores `&y` into `r` (borrow-liveness monitor).
//~ ERROR R-Escape @11
//~ UNCHECKED violation borrow-liveness
fn main() -> Int {
    let z = 1;
    let r = &z;
    let g = |p: &mut &Int, q: &Int| -> Unit { *p = q; };
    {
        let y = 5;
        g(&mut r, &y);
    };
    *r
}
