// corpus.md §5.K.208 R-field-loop-of-a-literal-of-a-type-that-may-be-an-enum ❌ W-FieldLoop: `T { [f]: … }` builds a struct, and `T: reflect` may be an enum
// Found by breaking the self-hosted check: with a mutant of `range` (reflect.weir) it told otherwise, and no other case showed it.
//~ ERROR W-FieldLoop @7
//~ UNCHECKED outcome
effect Default<Self_> { tail op default() -> Self_; }
handler DeriveDefault<T: reflect> for Default<T> {
    tail default() { T { [f]: with h = canon Default<f> {} } }
}
fn main() -> Int { 0 }
