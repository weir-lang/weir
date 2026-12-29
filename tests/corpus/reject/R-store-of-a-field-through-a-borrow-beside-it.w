// corpus.md §5.K.208 R-store-of-a-field-through-a-borrow-beside-it ❌ R-Store, R-SharedState: a clause stores one borrow of its state through another, into storage that outlives the handler, in a field that is not `mut`
// Found by breaking the self-hosted check: with a mutant of `stored` (escape.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-SharedState @8
//~ ERROR R-Store @8
//~ UNCHECKED outcome
struct F: forget { a: &mut &Int, b: &Int }
effect E { tail op go() -> Unit;}
handler H(f: F) for E { tail go() { *self.f.a = self.f.b;} }
fn main() -> Int { 0}
