// corpus.md §5.U A-for-binder-let-borrow-break ✅ R-Escape: a body `let` borrowing a counted `for`'s binder ends with the body block, before the `break` ends the binder's scope, so it holds nothing there
//~ OUTCOME value 1
fn main() -> Int {
    let n = 0;
    for i in 0..3 {
        let r = &i;
        n = *r;
        if *r == 1 { break; } else { () };
    };
    n
}
