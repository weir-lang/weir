// corpus.md §5.U A-break-repointed ✅ R-Escape
//~ OUTCOME value 1

// `q` temporarily borrows inner local `x`, then is repointed to `&y` before `break`: at the `break` `q` no longer reaches `x`, so the block-end held-origin check passes.
fn main() -> Int {
    let y = 1;
    let q = &y;
    loop {
        let x = 5;
        q = &x;
        q = &y;
        break
    };
    *q
}
