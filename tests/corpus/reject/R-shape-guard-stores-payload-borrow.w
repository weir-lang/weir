// corpus.md §5.T R-shape-guard-stores-payload-borrow ❌ R-Loan

// What a guard stores into a local outside it holds on the abort paths that run it (decision 259), but a variant node, never owned, was filtered out of those stores: `r` kept no payload borrow of `e` after the `Catch`, so `e = Empty` did not end it (decision 306; found by the 30 s fuzzer on R-shape-guard-starts-new-child, `write-insert > stmt-guard@move`). The loan `&mut e`, never owned either, was filtered out too; `r` now keeps it, and `e = Empty` ends it, which the use reports first, as it does outside a guard (decision 709).
//~ ERROR R-Loan @15
//~ UNCHECKED violation shape
struct N: forget { x: Int }
enum E: forget { Full(N), Empty }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main() -> Int {
    let e = Full(N { x: 1 });
    let d = N { x: 0 };
    let r = &mut d.x;
    with c = Catch { c.throw("x") on_abort { match &mut e { Full(p) => { r = &mut p.x; () }, Empty => () }; } };
    e = Empty;
    *r
}
