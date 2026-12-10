// corpus.md §5.W.17 A-derive-decode-empty-enum ✅ W-FieldLoop: a derived `Decode` of an empty enum runs no iteration of its variant loop and throws after it

// `Void` has no variant, so the variant loop holding the reflected literal runs no iteration (W-FieldLoop clause 3) and the clause reaches its tail, which throws `tag`; `Catch` ends the `with` with 0. Value 0, trace `tag`.
// --- shared setup ---
effect Decode<Self_> { fallible op decode(n: usize) -> Self_ row { Throw }; }
handler DeriveDecode<T: reflect(Decode)>[t: Throw] for Decode<T> {
    fallible decode(n: usize) {
        comptime for v in variants<T>() {
            if v.index == n {
                return [v] { [f]: with h = canon Decode<f>[t] { h.decode(n) } }
            } else { () }
        };
        t.throw("tag")
    }
}
handler Catch for Throw { raise throw(m: Str) { event(m); 0 } }
enum Void: forget {}
canon Decode<Void> = DeriveDecode<Void>;
// --- case ---
//~ OUTCOME value 0
//~ TRACE tag
fn main() -> Int {
    with t = Catch {
        let v = with h = canon Decode<Void>[t] { h.decode(0usize) };
        match v {}
    }
}
//| enum Void {}
//| impl Decode for Void = DeriveDecode;
