// corpus.md §5.S.7 A-mut-copy-loop-body-copy-carried ✅ value 1: a loop body copies `r` into its own `q`, then `q` into `c`, declared before the loop; the copy's loan crosses the back edge (decision 8040)
// `copy_sites` cannot type `q` before the loop (the body binds it), so the pass makes that copy's loan node and the loop makes it and runs again (`copy_sites_made`); without the rerun the loan is a node of the iteration and `c` an escape at the back edge (R-Escape). Kills `copy_sites_made -> vec![]` and its `delete !` (r7820 K6Mut mutants 49, 51).
//~ OUTCOME value 1
fn main() -> Int {
    let n = 1;
    let r = &mut n;
    let z = 0;
    let c = &mut z;
    let i = 0;
    loop {
        if i == 2 { break } else { () };
        let q = r;
        c = q;
        i = i +% 1
    };
    *c
}
