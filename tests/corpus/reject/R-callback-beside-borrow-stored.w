// corpus.md §5.L.4 R-callback-beside-borrow-stored ❌ R-Escape: as A-callback-fn-arg-twice, an argument handed beside a `fn` one: a borrow argument is still what a callee may store through the `&mut`
// The boundary of decision 1021: `keep` stores `&y` into `r`, read after `y`'s block ended (borrow-liveness monitor).
//~ ERROR R-Escape @11
//~ UNCHECKED violation borrow-liveness
fn keep<V: copy>(p: &mut V, q: V, f: fn(&mut V) -> Unit) -> Unit { *p = q; f(p) }
fn main() -> Int {
    let z = 1;
    let r = &z;
    {
        let y = 5;
        keep<&Int>(&mut r, &y, |p: &mut &Int| -> Unit { () });
    };
    *r
}
