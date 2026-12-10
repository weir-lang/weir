// corpus.md §5.W.17 A-derive-decode-prefix ✅ W-FieldLoop, R-Edge: a derived `Decode` aborts at a struct's second field and destroys the first

// `DeriveDecode` builds the struct as a reflected literal `T { [f]: … }`. Decoding `k: Int` from 0 throws; the abort leaves the literal with `r` evaluated, and the literal owns that prefix (W-FieldLoop clause 5): it destroys `r` (trace `drop`) before `Catch` runs (`zero`), as an allocation owns its operand (R-Edge clause 11). The destruction is checked as `destroy` of a `Pair` under the abort's causes.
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
struct Pair: destruct { r: Res, k: Int }
canon Decode<Pair> = DeriveDecode<Pair>;
// --- case ---
//~ OUTCOME value 0
//~ TRACE drop, zero
fn main() -> Int {
    with t = Catch {
        let p = with h = canon Decode<Pair>[t] { h.decode(0) };
        destroy p;
        1
    }
}
//| trait Decode { fn decode(n: Int) -> Self with Throw; }
//| impl DeriveDecode<T: reflect struct(Decode)> Decode for T {
//|     fn decode(n: Int) -> T with Throw {
//|         T { [f]: f::decode(n) }
//|     }
//| }
//| struct Pair { r: Res, k: Int }
//| impl Decode for Pair = DeriveDecode;
//| fn main() -> Int { with Catch { let p = Pair::decode(0); 1 } }
