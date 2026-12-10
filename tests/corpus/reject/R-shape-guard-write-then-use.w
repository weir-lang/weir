// corpus.md §5.T R-shape-guard-write-then-use ❌ R-Loan
// As R-shape-guard-write-payload-stored, the guard itself using `r` after its write: the guard is checked where the abort runs it, so its write ends the loan `r` holds (decisions 319, 718).
//~ ERROR R-Loan @13
//~ UNCHECKED violation shape
struct N: forget { x: Int }
enum E: forget { Full(N), Empty }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main() -> Int {
    let e = Full(N { x: 1 });
    let d = N { x: 0 };
    let r = &mut d.x;
    with c = Catch {
        { match &mut e { Full(p) => { r = &mut p.x; () }, Empty => () }; c.throw("x") } on_abort { e = Empty; *r = 5; }
    };
    0
}
