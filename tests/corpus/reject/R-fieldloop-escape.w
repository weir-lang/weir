// corpus.md §5.W.17 R-fieldloop-escape ❌ W-FieldLoop

// `keep`, declared before the loop, would hold a `&f` past the iteration whose field type `f` names: a value whose type names a field binder is stored where that type is not named (W-FieldLoop clause 2). Static only.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
// --- case ---
//~ ERROR W-FieldLoop @15
handler Keep<T: reflect struct(Eq)> for Eq<T> {
    tail eq(__self: &T, o: &T) {
        let zero = 0;
        let keep: &Int = &zero;
        comptime for f in fields<T>() {
            let same = with h = canon Eq<f> { h.eq(&__self.[f], &o.[f]) };
            if same { () } else { return false };
            keep = &__self.[f];
        };
        true
    }
}
fn main() -> Int { 0 }
//| impl Keep<T: reflect struct(Eq)> Eq for T {
//|     fn eq(&self, o: &T) -> Bool {
//|         let zero = 0;
//|         let keep: &Int = &zero;
//|         comptime for f in fields::<T>() { if !self.[f].eq(&o.[f]) { return false } keep = &self.[f]; }
//|         true
//|     }
//| }
