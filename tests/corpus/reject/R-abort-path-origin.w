// corpus.md §5.K.9 R-abort-path-origin ❌ R-Escape
// The abort path leaves `b` borrowing `x`; only the normal path resets it. Past the `with`, `b`'s origins are the join of both paths (borrow-liveness monitor). The abort path leaves `b` borrowing `x`; only the normal path resets it to `&outer`. Past the `with`, `b`'s origins join both paths.
//~ ERROR R-Escape @12
//~ UNCHECKED violation borrow-liveness
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
fn main() -> Int {
    let outer = 0;
    let r = {
        let x = 1;
        let b = &outer;
        with c = Catch { b = &x; if true { c.throw("e") } else { () }; b = &outer; () };
        b
    };
    *r
}
//| let r = { let x = 1; let b = &outer;
//|   with c = Catch { b = &x; if true { c.throw("e") } else { () }; b = &outer; () }; b };
