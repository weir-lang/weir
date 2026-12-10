// corpus.md §5.S.2 R-loan-received-child-mm-struct ❌ R-Loan: a closure `f` calls captures a function's `&mut &mut S2` parameter, borrows `(**x).r` shared, writes through it, then reads through the borrow (hole 7132: G6)
// The child's body is a closure literal over the captured stand-ins, so the write ends `y`'s loan. Unchecked, frozen-referent reports `**y`. Witness: spikes/r7100-entry/l-child-fnparam-mmS.w (cell G6, spikes/r7100-entry/entry-audit.md). Vehicle (round r13000): the `Nursery` child that ran this closure is now a plain call of it; the stack was incidental to the property, which is the closure's write, and the run's verdict is unchanged.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn f(x: &mut &mut S2) -> Unit {
    {
        let k = || -> Unit {
            let y = &(**x).r;
            *(**x).r = 5;
            let z = **y;
        };
        k()
    }
}
fn main() -> Int {
    let n = 0;
    let s2 = S2 { r: &mut n };
    let m = &mut s2;
    f(&mut m);
    n
}
