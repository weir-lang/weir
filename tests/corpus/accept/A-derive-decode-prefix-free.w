// corpus.md §5.W.17 A-derive-decode-prefix-free ✅ R-Canon, R-DropRow: A-derive-decode-prefix-undeclared with `Free` in `Decode`'s row: the row's `Free` serves the installation's region, the declaration's `_` (decision 5210); was R-DropRow from decision 2701
// Decision 2701 held `Two`'s `Box[home] Res` to a Δ_inst serving no region the declaration names. `DeriveDecode` is region-bound (its `al` and `fr` serve its `_`), so resolution binds the `_` of `Two[_]` to the region the installation's row capabilities serve (R-Canon clause 8), and the declaration's pool serves it (clause 11). R-canon-row-free-home is the neighbour where an arena's `free` meets a heap box: R-Canon at its installation now. Here the installation's `Alloc` and `Free` serve the heap, as the box's home: the abort frees the box through that `Alloc` (trace `drop`) before `Catch` runs (`zero`).
// --- shared setup ---
effect Decode<Self_> { fallible op decode(n: Int) -> Self_ row { Throw, Alloc, Free }; }
handler DecInt[t: Throw] for Decode<Int> {
    fallible decode(n: Int) { if n == 0 { t.throw("zero") } else { n } }
}
canon Decode<Int> = DecInt;
struct Res: destruct { n: Int } drop { event("drop") }
handler DecBox[al: Alloc] for Decode<Box[_] Res> { fallible decode(n: Int) { new[al] Res { n: n } } }
canon Decode<Box[_] Res> = DecBox;
handler DeriveDecode<T: reflect struct(Decode)>[t: Throw, al: Alloc, fr: Free] for Decode<T> {
    fallible decode(n: Int) {
        T { [f]: with h = canon Decode<f>[t, al, fr] { h.decode(n) } }
    }
}
handler Catch for Throw { raise throw(m: Str) { event(m); 0 } }
struct Two: destruct { b: Box[home] Res, k: Int }
// --- case ---
// Unchecked: value 0, trace `drop, zero`.
// The installation's `Alloc` and `Free` serve the heap, as the box's home here.
canon Decode<Two[_]> = DeriveDecode<Two[_]>;
fn main[al: Alloc, fr: Free]() -> Int {
    with t = Catch {
        let p = with h = canon Decode<Two>[t, al, fr] { h.decode(0) };
        destroy p;
        1
    }
}
//| trait Decode { fn decode(n: Int) -> Self with Throw, Alloc, Free; }
//| impl DeriveDecode<T: reflect struct(Decode)> Decode for T { … }
//| struct Two { b: Box<Res> in home, k: Int }
//| impl Decode for Two = DeriveDecode;
