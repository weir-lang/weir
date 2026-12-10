// corpus.md §5.K.30 A-invariant-const-bound ✅ R-Invariant: an invariant may compare a field with an integer constant
// `lvl <= 10usize` is a term with no field; the literal `lvl: 3usize` establishes it.
//~ OUTCOME value 3
struct Level: forget copy invariant lvl <= 10usize { lvl: usize }
fn main() -> usize { let l = Level { lvl: 3usize }; l.lvl }
