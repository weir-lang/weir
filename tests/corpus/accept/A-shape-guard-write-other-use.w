// corpus.md §5.T A-shape-guard-write-other-use ✅ R-shape-guard-write-then-use's neighbour
// The guard writes another enum before using `r` (decision 319).
//~ OUTCOME value 0
struct N: forget { x: Int }
enum E: forget { Full(N), Empty }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main() -> Int {
    let e = Full(N { x: 1 });
    let d = N { x: 0 };
    let o = Full(N { x: 2 });
    let r = &mut d.x;
    with c = Catch {
        { match &mut e { Full(p) => { r = &mut p.x; () }, Empty => () }; c.throw("x") } on_abort { o = Empty; *r = 5; }
    };
    0
}
