// corpus.md §5.L.4 R-function-call-write-back ❌ R-Store: as A-callback-call-no-write-back, but a function `stash` is handed the same arguments: its body may store one through the other, so the write-back stays
// The boundary of decision 1021: `stash` stores `&local` into `*p`, which `main` reads after `apply` returned (borrow-liveness monitor).
//~ ERROR R-Store @9
//~ UNCHECKED violation borrow-liveness
fn stash(d: &mut &Int, s: &Int) -> Unit { *d = s; }
fn apply(p: &mut &Int, f: fn(&mut &Int, &Int) -> Int) -> Int {
    let local = 3;
    let n = f(p, &local);
    stash(p, &local);
    n
}
fn main() -> Int {
    let z = 1;
    let r = &z;
    let n = apply(&mut r, |p: &mut &Int, q: &Int| -> Int { *q *% **p });
    n +% *r
}
