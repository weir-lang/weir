// corpus.md §5.T A-shape-guard-stores-payload-borrow-unwritten ✅ A guard may store a payload borrow into an outer local that the abort path then reads, while the variant is unchanged
// R-shape-guard-stores-payload-borrow without `e = Empty` (decision 306).
//~ OUTCOME value 1
struct N: forget { x: Int }
enum E: forget { Full(N), Empty }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main() -> Int {
    let e = Full(N { x: 1 });
    let d = N { x: 0 };
    let r = &mut d.x;
    with c = Catch { c.throw("x") on_abort { match &mut e { Full(p) => { r = &mut p.x; () }, Empty => () }; } };
    *r
}
