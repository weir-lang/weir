// corpus.md §5.S.2 R-loan-received-on-abort-mm-struct ❌ R-Loan: an `on_abort` block writes through the `&mut` a function's `&mut &mut S2` parameter reaches while a shared borrow of `(**x).r` made before it is live, then reads through it (hole 7132: G6)
// `on_abort` runs in its function's context and inherits `x`'s stand-ins, so the write ends `y`'s loan. Unchecked, frozen-referent reports `**y` when `fail` aborts. Witness: spikes/r7100-entry/l-onabort-mmS.w (cell G6, spikes/r7100-entry/entry-audit.md).
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
effect Fail { raise op fail() -> Unit; }
handler F for Fail { raise fail() { 0 } }
fn f[e: Fail](x: &mut &mut S2) -> Int {
    let y = &(**x).r;
    e.fail() on_abort {
        *(**x).r = 5;
        let z = **y;
    };
    1
}
fn main() -> Int {
    let n = 0;
    let s2 = S2 { r: &mut n };
    let m = &mut s2;
    with e = F { f[e](&mut m) }
}
