// corpus.md §5.S.2 R-loan-received-capture-mm-struct ❌ R-Loan: a closure capturing a function's `&mut &mut S2` parameter borrows `(**x).r` shared, writes through it, then reads through the borrow (hole 7132: G6)
// The capture renames the function's stand-ins into the closure, so the write lands on the `&mut`'s stand-in and ends `y`'s loan. Unchecked, frozen-referent reports `**y`. Witness: spikes/r7100-entry/l-capture-fnparam-mmS.w (cell G6, spikes/r7100-entry/entry-audit.md).
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn f(x: &mut &mut S2) -> Int {
    let g = || -> Int {
        let y = &(**x).r;
        *(**x).r = 5;
        **y
    };
    g()
}
fn main() -> Int {
    let n = 0;
    let s2 = S2 { r: &mut n };
    let m = &mut s2;
    f(&mut m)
}
