// corpus.md §5.K.207 R-kinds-copy-linear-parameter-is-forgotten ❌ R-Kinds: `U: linear copy` is refused at its declaration, and a `U` left unconsumed in the body is no second fault: a `copy` value is forgotten
// One report for one mistake.
//~ ERROR R-Kinds @5
//~ UNCHECKED outcome
fn g<U: linear copy>(a: U) -> Int { 0 }
fn main() -> Int { 0 }
