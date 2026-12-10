// corpus.md §5.K.1 R-borrow-escape ❌ R-Escape A borrow of a block's local cannot outlive the block that introduces its origin


//~ ERROR R-Escape @7
//~ UNCHECKED violation borrow-liveness
fn main() -> Int {
    let b = { let x = 1; &x };
    *b
}
//| let b = { let x = 1; &x };
//| *b
