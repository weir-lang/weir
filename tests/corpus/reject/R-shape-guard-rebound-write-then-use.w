// corpus.md §5.T R-shape-guard-rebound-write-then-use ❌ R-Loan
// The guarded expression re-points `m` from `e1` to `e2` and makes `r` a payload borrow of `e2`; the guard's `*m = Empty`, checked where the abort runs it and `m` points to `e2`, ends the loan `r` holds, then reads `*r` (decisions 705, 718).
//~ ERROR R-Loan @15
//~ UNCHECKED violation shape
struct N: forget { x: Int }
enum E: forget { Full(N), Empty }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main() -> Int {
    let e1 = Full(N { x: 1 });
    let e2 = Full(N { x: 2 });
    let d = 0;
    let r = &d;
    let m = &mut e1;
    with c = Catch {
        { m = &mut e2; match &e2 { Full(p) => { r = &p.x; () }, Empty => () }; c.throw("x") } on_abort { *m = Empty; let v = *r; () }
    };
    0
}
