// corpus.md §5.W.17 R-fieldloop-init-some-paths ❌ R-Init

// `o.[f]` on uninitialised storage, here on one branch only: a field loop initialises nothing, so the store is R-Init (clause 3; build the value as a reflected literal, W-FieldLoop clause 5), and `o` is still uninitialised where it is read (R-Init). Static only.
// --- shared setup ---
effect Decode<Self_> { fallible op decode(n: Int) -> Self_ row { Throw }; }
handler DecInt[t: Throw] for Decode<Int> {
    fallible decode(n: Int) { if n == 0 { t.throw("zero") } else { n } }
}
canon Decode<Int> = DecInt;
struct Res: destruct { n: Int } drop { event("drop") }
handler DecRes for Decode<Res> { tail decode(n: Int) { Res { n: n } } }
canon Decode<Res> = DecRes;
// --- case ---
//~ ERROR R-Init @20
//~ ERROR R-Init @22
handler MaybeDecode<T: reflect struct(Decode)>[t: Throw] for Decode<T> {
    fallible decode(n: Int) {
        let o: T = uninit;
        comptime for f in fields<T>() {
            if n == 1 { o.[f] = with h = canon Decode<f>[t] { h.decode(n) } } else { () }
        };
        o
    }
}
fn main() -> Int { 0 }
