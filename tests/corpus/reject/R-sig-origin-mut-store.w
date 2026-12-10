// corpus.md §5.D.1 R-sig-origin-mut-store ❌ R-Escape
// A declared return origin `-> &{a} Int` narrows only the result's origins, not what the callee may store through an `&mut` parameter (`write_back` still adds `b`'s origins to `m`'s holder), so storing `b` into `*m` and reading `*m` after `b`'s referent ends is rejected (R-Escape; borrow-liveness monitor).
//~ ERROR R-Escape @9
//~ UNCHECKED violation borrow-liveness
fn stash(a: &Int, m: &mut &Int, b: &Int) -> &{a} Int { *m = b; a }
fn main() -> Int {
    let x = 1;
    let slot = &x;
    { let y = 2; let _r = stash(&x, &mut slot, &y); () };
    *slot
}
