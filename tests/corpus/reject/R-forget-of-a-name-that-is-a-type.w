// corpus.md §5.K.208 R-forget-of-a-name-that-is-a-type ❌ W-Name: `Ordering` is a type, and `forget` ends the owner in a place
// Found by breaking the self-hosted check: with a mutant of `ended` (call.weir) it told otherwise, and no other case showed it.
//~ ERROR W-Name @5
fn main() -> Int {
    forget Ordering;
    0
}
