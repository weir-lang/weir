// corpus.md §5.K.207 R-escape-param-borrows-local ❌ R-Escape: a borrow of a local is assigned to a parameter that is a borrow: the parameter outlives the body's block
// Nothing reads `a` after it; the rule holds at the block's end.
//~ ERROR R-Escape @5
//~ UNCHECKED outcome
fn g(a: &Int) -> Int { let x = *a; a = &x; *a }
fn main() -> Int { let y = 3; g(&y) }
