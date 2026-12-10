// corpus.md §5.W.17 R-fieldloop-other-type ❌ W-FieldLoop

// `f` is a field of `T`, and `*q` is a `P`: `q.[f]` names a field of the wrong type's declaration (W-FieldLoop clause 4). Static only.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
struct P: forget copy { a: Int }
// --- case ---
//~ ERROR W-FieldLoop @13
handler H<T: reflect struct(Eq)> for Eq<T> {
    tail eq(__self: &T, o: &T) {
        let p = P { a: 1 };
        let q = &p;
        comptime for f in fields<T>() { let r = &q.[f]; () };
        true
    }
}
fn main() -> Int { 0 }
