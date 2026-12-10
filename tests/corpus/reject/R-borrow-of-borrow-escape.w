// corpus.md §5.K.4 R-borrow-of-borrow-escape ❌ R-Escape

// `&r` borrows the local `r` itself, and `r` dies with the block.
//~ ERROR R-Escape @8
//~ UNCHECKED violation borrow-liveness
fn main() -> Int {
    let x = 1;
    let b = { let r = &x; &r };
    **b
}
//| let x = 1; let b = { let r = &x; &r }; **b
