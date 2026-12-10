// corpus.md §5.W.17 A-derive-decode-enum ✅ W-FieldLoop: a derived `Decode` of an enum returns a reflected variant literal from the variant loop's matching iteration

// `[v] { [f]: e }` builds variant `v` from `e` evaluated once per payload field, each through `canon Decode<f>` (W-FieldLoop clause 5). Tag 1 builds `Seg(Res { n: 1 }, 7)`; tag 0 builds the nullary `Dot`, evaluating nothing. `main` destroys the `Res` (trace `drop`) and adds `Seg`'s `7` to `Dot`'s 100: value 107, the hand-written decoder's.
// --- shared setup ---
effect Decode<Self_> { fallible op decode(n: usize) -> Self_ row { Throw }; }
handler DecInt[t: Throw] for Decode<Int> {
    fallible decode(n: usize) { if n == 0usize { t.throw("zero") } else { 7 } }
}
canon Decode<Int> = DecInt;
struct Res: destruct { n: Int } drop { event("drop") }
handler DecRes for Decode<Res> { tail decode(n: usize) { Res { n: 1 } } }
canon Decode<Res> = DecRes;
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
enum Shape: destruct { Dot, Seg(Res, Int) }
canon Decode<Shape> = DeriveDecode<Shape>;
// --- case ---
//~ OUTCOME value 107
//~ TRACE drop
fn main() -> Int {
    with t = Catch {
        let s = with h = canon Decode<Shape>[t] { h.decode(1usize) };
        let k = match s { Dot => 0, Seg(r, k) => { destroy r; k } };
        let d = with h = canon Decode<Shape>[t] { h.decode(0usize) };
        let z = match d { Dot => 100, Seg(r, k) => { destroy r; k } };
        k +% z
    }
}
//| trait Decode { fn decode(n: usize) -> Self with Throw; }
//| impl DeriveDecode<T: reflect(Decode)> Decode for T {
//|     fn decode(n: usize) -> T with Throw {
//|         comptime for v in variants::<T>() {
//|             if v.index == n { return [v] { [f]: f::decode(n) } }
//|         }
//|         throw("tag")
//|     }
//| }
//| enum Shape { Dot, Seg(Res, Int) }
//| impl Decode for Shape = DeriveDecode;
