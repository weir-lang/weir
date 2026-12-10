// corpus.md §5.T R-shape-canonical-guard-write ❌ R-Loan
// A canonical guard's consumer writes `e` through the `&mut` its value holds: its abort paths retire `e`'s variant, so `r` borrows a changed variant after the `Catch` (decision 319).
//~ ERROR R-Loan @17
//~ UNCHECKED violation shape
struct N: forget { x: Int }
enum E: forget { Full(N), Empty }
handler Catch for Throw { raise throw(m: Str) { () } }
#[on_abort = undo]
struct Tx: linear { m: &mut E }
fn undo(tx: Tx) -> Unit { *tx.m = Empty; discard tx }
fn main() -> Int {
    let e = Full(N { x: 1 });
    let d = N { x: 0 };
    let r = &mut d.x;
    let tx = Tx { m: &mut e };
    with c = Catch {
        { match &mut e { Full(p) => { r = &mut p.x; () }, Empty => () }; c.throw("x") } on_abort tx
    };
    *r = 2;
    0
}
