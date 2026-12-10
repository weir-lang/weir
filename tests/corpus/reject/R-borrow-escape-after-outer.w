// corpus.md §5.K.4 R-borrow-escape-after-outer ❌ R-Escape

// The escaping origin is the block's own local, not an earlier local of the function.
//~ ERROR R-Escape @8
//~ UNCHECKED violation borrow-liveness
fn main() -> Int {
    let y = 0;
    let b = { let x = 1; &x };
    *b +% y
}
//| let y = 0; let b = { let x = 1; &x }; *b + y
