// corpus.md §5.T R-shape-guard-write-payload-stored ❌ R-Loan
// The guarded expression stores a payload borrow of `e` into the outer `r`; the guard, checked before the `match` made `e`'s variant node, writes `e`: on the abort path `r` borrows a changed variant (decision 319). That write also ends the loan `&mut e` that `r` holds there, which the use reports first, as it does outside a guard (decision 703).
//~ ERROR R-Loan @15
//~ UNCHECKED violation shape
struct N: forget { x: Int }
enum E: forget { Full(N), Empty }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main() -> Int {
    let e = Full(N { x: 1 });
    let d = N { x: 0 };
    let r = &mut d.x;
    with c = Catch {
        { match &mut e { Full(p) => { r = &mut p.x; () }, Empty => () }; c.throw("x") } on_abort { e = Empty; }
    };
    *r = 2;
    0
}
