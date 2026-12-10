// corpus.md §5.T A-shape-guard-write-borrow-rebound ✅ R-shape-guard-write-payload-stored's neighbour
// `r` is borrowed again after the `Catch` (decision 319).
//~ OUTCOME value 0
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
    r = &mut d.x;
    *r = 2;
    0
}
