// corpus.md §5.W.17 R-fieldloop-init-uninit ❌ R-Init

// `o.[f] = …` on `uninit` storage in a field loop: each iteration sets a different field, so the loop ends no iteration with `o` initialised as it found it: the store is R-Init (clause 3 has no field-loop exception), and `o` is uninitialised where it is returned (R-Init) (decision 823, step B4). A reflected literal `T { [f]: … }` builds the value instead (A-derive-decode-prefix). Static only.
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
handler DeriveDecode<T: reflect struct(Decode)>[t: Throw] for Decode<T> {
    fallible decode(n: Int) {
        let o: T = uninit;
        comptime for f in fields<T>() {
            o.[f] = with h = canon Decode<f>[t] { h.decode(n) };
        };
        o
    }
}
fn main() -> Int { 0 }
