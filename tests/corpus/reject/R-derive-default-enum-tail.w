// corpus.md §5.W.17 R-derive-default-enum-tail ❌ R-Canon

// A derived `Default` over `reflect(Default)` returns variant 0's literal from inside the variant loop, which may run no iteration (an empty enum has no variant, W-FieldLoop clause 3), and ends in `loop {}` after it; `default` is `terminates`, so the canonical handler is not within the trait bound (R-Canon clause 3, with a note at the `loop`). The same R-Canon also names a second cause: installing `canon Default<f>` and performing `default()`, which takes no `&Self` argument to descend, the handler lies on a cycle that need not end (clauses 6 and 9), so no derived `Default` is `terminates` at all (decisions 823, 3815; R-derive-default-terminates-struct). An enum's `Default` is written by hand. Static only.
// --- shared setup ---
effect Default<Self_> { tail op default() -> Self_ terminates; }
handler DefInt for Default<Int> { tail default() { 0 } }
canon Default<Int> = DefInt;
handler DeriveDefault<T: reflect(Default)> for Default<T> {
    tail default() {
        comptime for v in variants<T>() {
            if v.index == 0usize {
                return [v] { [f]: with h = canon Default<f> { h.default() } }
            } else { () }
        };
        loop {}
    }
}
enum Void: forget {}
// --- case ---
//~ ERROR R-Canon @21
canon Default<Void> = DeriveDefault<Void>;
fn main() -> Int { 0 }
