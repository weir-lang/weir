// corpus.md §5.U A-for-binder-holder-repointed ✅ R-Escape: R-for-binder-holder-break's neighbour: `r` borrows the binder `i`, then is pointed back at `z` before the `break` ends the binder's scope
//~ OUTCOME value 5
fn main() -> Int {
    let z = 5;
    let r = &z;
    for i in 0..1 {
        r = &i;
        r = &z;
        break;
    };
    *r
}
