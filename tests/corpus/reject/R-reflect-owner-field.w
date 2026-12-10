// corpus.md §5.W.17 R-reflect-owner-field ❌ R-Reflect

// `Owned`'s field `p` is an owner, which owns the value's home (R-Home clause 15): a literal of `Owned` over abstract fields could not bring the owner whose region becomes the home, so `reflect` admits no type with an owner field (R-Reflect clause 2). Static only.
// --- shared setup ---
effect Decode<Self_> { fallible op decode(n: Int) -> Self_ row { Throw }; }
handler DeriveDecode<T: reflect struct(Decode)>[t: Throw] for Decode<T> {
    fallible decode(n: Int) { T { [f]: with h = canon Decode<f>[t] { h.decode(n) } } }
}
struct Owned: forget { p: Arena, n: Int }
// --- case ---
//~ ERROR R-Reflect @12
canon Decode<Owned> = DeriveDecode<Owned>;
fn main() -> Int { 0 }
