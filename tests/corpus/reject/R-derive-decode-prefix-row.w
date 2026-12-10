// corpus.md §5.W.17 R-derive-decode-prefix-row ❌ R-DropRow (its R-Canon at the `canon`s went with decision 4451)

// An abort after `b` is decoded destroys the reflected literal's prefix, a `Box[home] Res`, whose `free` needs `Free`; `T`'s `drops {}` bound on `DeriveDecode` lacks it, and the installation supplies only `Decode`'s row `{ Throw, Alloc }` (R-Canon clause 3, W-FieldLoop clause 5). Decision 2907 (hole 2802): `DecBox` and `DeriveDecode` take the row's `Alloc`, serving the installation's region, which `Box[_] Res` and `Two[_]` name, so both `canon` declarations are R-Canon. Unchecked, the installation's `Alloc` frees the prefix's box (decision 637), so the run is clean.
// --- shared setup ---
effect Decode<Self_> { fallible op decode(n: Int) -> Self_ row { Throw, Alloc }; }
handler DecInt[t: Throw] for Decode<Int> {
    fallible decode(n: Int) { if n == 0 { t.throw("zero") } else { n } }
}
canon Decode<Int> = DecInt;
struct Res: destruct { n: Int } drop { event("drop") }
handler DecBox[al: Alloc] for Decode<Box[_] Res> { fallible decode(n: Int) { new[al] Res { n: n } } }
canon Decode<Box[_] Res> = DecBox;
handler DeriveDecode<T: drops {} reflect struct(Decode)>[t: Throw, al: Alloc] for Decode<T> {
    fallible decode(n: Int) {
        T { [f]: with h = canon Decode<f>[t, al] { h.decode(n) } }
    }
}
handler Catch for Throw { raise throw(m: Str) { 0 } }
struct Two: destruct { b: Box[home] Res, k: Int }
// --- case ---
//~ ERROR R-DropRow @22
canon Decode<Two[_]> = DeriveDecode<Two[_]>;
fn main[al: Alloc, fr: Free]() -> Int {
    with t = Catch {
        let p = with h = canon Decode<Two>[t, al] { h.decode(0) };
        destroy p;
        1
    }
}
//| impl DeriveDecode<T: drops {} reflect struct(Decode)> Decode for T { … }
//| struct Two { b: Box<Res> in home, k: Int }
//| impl Decode for Two = DeriveDecode;
