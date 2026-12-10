// corpus.md §5.W.17 R-variant-match-other-type ❌ W-FieldLoop

// `v` ranges over `T`'s variants and `q` is a `P`: the by-borrow variant `match` is on a place of the reflected type only (W-FieldLoop clause 6). Static only.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
struct P: forget copy { a: Int }
// --- case ---
//~ ERROR W-FieldLoop @12
handler H<T: reflect(Eq)> for Eq<T> {
    tail eq(__self: &T, o: &T) {
        let q = P { a: 1 };
        comptime for v in variants<T>() { match &q { [v] => (), _ => () } };
        true
    }
}
fn main() -> Int { 0 }
