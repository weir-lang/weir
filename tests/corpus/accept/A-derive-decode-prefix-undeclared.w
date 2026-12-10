// corpus.md §5.W.17 A-derive-decode-prefix-undeclared ✅ R-Canon, R-DropRow: a derived `Decode` with no `drops` bound written destroys a boxed prefix with the trait row's `Alloc`, which serves the installation's region, where resolution binds the declaration's `_` (decision 5210); was R-DropRow from decision 2701, accepted from 637 before
// R-derive-decode-prefix-row with `T`'s `drops` bound left unwritten: the reflected literal's prefix destroy is a `destroy` of `T` in the clause, so `T` is in the handler's destroyed parameters (R-TypeBound clause 9) and its argument's glue must run on the trait row `{ Throw, Alloc }` (R-Canon clause 11). `Two`'s `Box[home] Res` frees in its home, the declaration's `_`, which `DeriveDecode`'s row `Alloc` serves: `DeriveDecode` is region-bound, so resolution binds the `_` of `Two[_]` to the region the installation's `Alloc` serves (R-Canon clause 8), as it binds the handler's own. The box, allocated through the same `Alloc`, is freed through it (trace `drop`).
// --- shared setup ---
effect Decode<Self_> { fallible op decode(n: Int) -> Self_ row { Throw, Alloc }; }
handler DecInt[t: Throw] for Decode<Int> {
    fallible decode(n: Int) { if n == 0 { t.throw("zero") } else { n } }
}
canon Decode<Int> = DecInt;
struct Res: destruct { n: Int } drop { event("drop") }
handler DecBox[al: Alloc] for Decode<Box[_] Res> { fallible decode(n: Int) { new[al] Res { n: n } } }
canon Decode<Box[_] Res> = DecBox;
handler DeriveDecode<T: reflect struct(Decode)>[t: Throw, al: Alloc] for Decode<T> {
    fallible decode(n: Int) {
        T { [f]: with h = canon Decode<f>[t, al] { h.decode(n) } }
    }
}
handler Catch for Throw { raise throw(m: Str) { 0 } }
struct Two: destruct { b: Box[home] Res, k: Int }
// --- case ---
canon Decode<Two[_]> = DeriveDecode<Two[_]>;
fn main[al: Alloc, fr: Free]() -> Int {
    with t = Catch {
        let p = with h = canon Decode<Two>[t, al] { h.decode(0) };
        destroy p;
        1
    }
}
//| impl DeriveDecode<T: reflect struct(Decode)> Decode for T { … }
//| struct Two { b: Box<Res> in home, k: Int }
//| impl Decode for Two = DeriveDecode;
