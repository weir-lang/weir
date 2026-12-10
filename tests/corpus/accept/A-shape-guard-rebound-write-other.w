// corpus.md §5.T A-shape-guard-rebound-write-other ✅ R-shape-guard-rebound-write-then-use's neighbour
// `r` is a payload borrow of `e3`, which the guard's write through the re-pointed `m` does not reach (decision 705).
//~ OUTCOME value 0
struct N: forget { x: Int }
enum E: forget { Full(N), Empty }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main() -> Int {
    let e1 = Full(N { x: 1 });
    let e2 = Full(N { x: 2 });
    let e3 = Full(N { x: 3 });
    let d = 0;
    let r = &d;
    let m = &mut e1;
    with c = Catch {
        { m = &mut e2; match &e3 { Full(p) => { r = &p.x; () }, Empty => () }; c.throw("x") } on_abort { *m = Empty; let v = *r; () }
    };
    0
}
