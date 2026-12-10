// corpus.md §5.U A-exit-inner-holder-ended ✅ R-Escape: a `break` ends the inner block, and `x` with it, before it ends the outer one, so `x`'s borrow of `y` does not outlive `y` (decision 3665; formerly R-Escape)
//~ OUTCOME value 1
fn main() -> Int {
    let n = 0;
    loop {
        let y = 1;
        {
            let x = &y;
            n = *x;
            break;
        };
    };
    n
}
