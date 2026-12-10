// corpus.md §5.K.152 A-closure-store-helper-frozen-field ✅ R-Loan: A-closure-store-helper-nested-mut's holder with a shared `&Int` field: a write through `w` lands on what `w.m` points at, not on the `Int`s `w.z` may
// `w.z: &Int` is frozen (W-Type clause 15), so a write through `w` goes through `w.m` only (`Index::may_write_into`, decision 1141): the closure's `put` writes `s`, not `c`, which it is handed `&c` of. Value 7. (kills `src/check/index.rs` `replace == with != in Index::borrows_into`, under which a shared borrow among a holder's parts is written through: R-Loan at the `put` call)
//~ OUTCOME value 7
struct S: forget { r: &Int }
struct W: forget { m: &mut S, z: &Int }
fn put(h: &mut &Int, x: &Int) -> Unit { *h = x }
fn main() -> Int {
    let a = 0;
    let b = 1;
    let c = 7;
    let s = S { r: &a };
    let w = W { m: &mut s, z: &b };
    let f = || -> Unit { put(&mut w.m.r, &c) };
    f();
    *s.r
}
