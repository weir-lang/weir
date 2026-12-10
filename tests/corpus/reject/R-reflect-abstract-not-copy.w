// corpus.md §5.W.17 R-reflect-abstract-not-copy ❌ W-Move, R-Forget

// `T: reflect(Eq)` promises nothing of `T`'s kinds (R-Reflect clause 4), and a field binder's type is as abstract (W-FieldLoop clause 2): reading `__self.[f]` by value moves a field out of a borrow (W-Move), and `f` may need destruction, so `forget` does not apply (R-Forget), even if every instance were `copy`. Static only.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
// --- case ---
//~ ERROR W-Move @12
//~ ERROR R-Forget @13
handler Dup<T: reflect struct(Eq)> for Eq<T> {
    tail eq(__self: &T, o: &T) {
        comptime for f in fields<T>() {
            let x = __self.[f];
            forget x;
        };
        true
    }
}
fn main() -> Int { 0 }
