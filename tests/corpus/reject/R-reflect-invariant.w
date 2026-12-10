// corpus.md §5.W.17 R-reflect-invariant ❌ R-Reflect

// `Span` declares an invariant, which `DeriveDecode`'s literal `T { [f]: … }` over abstract fields cannot establish: `reflect` admits no type with an `invariant` (R-Reflect clause 2). Static only.
// --- shared setup ---
effect Decode<Self_> { fallible op decode(n: Int) -> Self_ row { Throw }; }
handler DecInt[t: Throw] for Decode<Int> {
    fallible decode(n: Int) { if n == 0 { t.throw("zero") } else { n } }
}
canon Decode<Int> = DecInt;
struct Res: destruct { n: Int } drop { event("drop") }
handler DecRes for Decode<Res> { tail decode(n: Int) { Res { n: n } } }
canon Decode<Res> = DecRes;
handler DeriveDecode<T: reflect struct(Decode)>[t: Throw] for Decode<T> {
    fallible decode(n: Int) {
        T { [f]: with h = canon Decode<f>[t] { h.decode(n) } }
    }
}
handler Catch for Throw { raise throw(m: Str) { event(m); 0 } }
struct Span: forget copy invariant lo <= hi { lo: Int, hi: Int }
// --- case ---
//~ ERROR R-Reflect @22
canon Decode<Span> = DeriveDecode<Span>;
fn main() -> Int { 0 }
//| struct Span: copy invariant lo <= hi { lo: Int, hi: Int }
//| impl Decode for Span = DeriveDecode;
