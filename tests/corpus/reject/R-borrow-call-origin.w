// corpus.md §5.K.5 R-borrow-call-origin ❌ R-Escape

// A call result may hold any borrow passed to it.
//~ ERROR R-Escape @8
//~ UNCHECKED violation borrow-liveness
fn identity(x: &Int) -> &Int { x }
fn main() -> Int {
    let b = { let x = 1; identity(&x) };
    *b
}
//| let b = { let x = 1; identity(&x) }; *b
