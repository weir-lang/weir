// corpus.md §5.W.17 A-derive-decode-enum-prefix ✅ W-FieldLoop, R-Edge: a reflected variant literal aborted at its second field destroys the first before the handler runs

// Decoding `Seg` with tag 1 decodes its `Res`, then its `Int`, which throws: the abort leaves the literal with one field evaluated, which the literal owns and destroys (trace `drop`) before `Catch` runs (`zero`), as the hand-written guarded decoder `let r = …; let k = … on_abort { destroy r; }; Seg(r, k)` does (W-FieldLoop clause 5). The destruction is checked once, as `destroy` of a `Shape` under the abort's causes. Value 0.
// --- shared setup ---
effect Decode<Self_> { fallible op decode(n: usize) -> Self_ row { Throw }; }
handler DecInt[t: Throw] for Decode<Int> {
    fallible decode(n: usize) { if n == 1usize { t.throw("zero") } else { 7 } }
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
//~ OUTCOME value 0
//~ TRACE drop, zero
fn main() -> Int {
    with t = Catch {
        let s = with h = canon Decode<Shape>[t] { h.decode(1usize) };
        match s { Dot => 1, Seg(r, k) => { destroy r; k } }
    }
}
//| enum Shape { Dot, Seg(Res, Int) }
//| impl Decode for Shape = DeriveDecode;
//| fn main() -> Int { with Catch { match Shape::decode(1) { Dot => 1, Seg(_, k) => k } } }
