// corpus.md §5.S.2 R-loan-received-within-mm-struct ❌ R-Loan: a function receiving `&mut &mut S2` borrows `(**x).r` shared and writes through it inside `within`, then reads through the borrow (hole 7132: G6)
// `within` runs in its function's context, so it inherits the stand-ins `x` gets (G3's root cause); the write in it ends `y`'s loan. Unchecked, frozen-referent reports `**y`. Witness: spikes/r7100-entry/l-within-fnparam-mmS.w (cell G6, spikes/r7100-entry/entry-audit.md).
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
limit soft = names only {} ground {};
fn f(x: &mut &mut S2) -> Int {
    let y = &(**x).r;
    within soft { *(**x).r = 5 };
    **y
}
fn main() -> Int {
    let n = 0;
    let s2 = S2 { r: &mut n };
    let m = &mut s2;
    f(&mut m)
}
