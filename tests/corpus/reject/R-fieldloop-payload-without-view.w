// corpus.md §5.W.17 R-fieldloop-payload-without-view ❌ W-FieldLoop

// `f` ranges over the payload of variant `v`, so `__self.[f]` reads a payload field without knowing `*__self` holds `v`: a payload field is read only through the binder `p` of `match &x { [v](p) => … }` (W-FieldLoop clauses 4 and 6). Static only.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
// --- case ---
//~ ERROR W-FieldLoop @14
handler H<T: reflect(Eq)> for Eq<T> {
    tail eq(__self: &T, o: &T) {
        comptime for v in variants<T>() {
            comptime for f in v.fields() {
                let same = with h = canon Eq<f> { h.eq(&__self.[f], &o.[f]) };
                if same { () } else { return false }
            }
        };
        true
    }
}
fn main() -> Int { 0 }
