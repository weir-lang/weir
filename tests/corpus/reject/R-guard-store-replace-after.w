// corpus.md §5.L.4 R-guard-store-replace-after ❌ R-Loan
// A guard stores a borrow of `b.x` into the outer `r`; after the `Catch`, `replace` swaps `b` and destroys the old box, and `r` is read: the loan the guard took holds on the abort path, so the `replace` ends it, as outside a guard (decision 709).
//~ ERROR R-Loan @16
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[a: Alloc, f: Free]() -> Int {
    let b = new[a] P { x: 1 };
    let s = 0;
    let r = &s;
    with c = Catch {
        c.throw("x") on_abort { r = &b.x; };
    };
    let m = replace(&mut b, new[a] P { x: 2 });
    destroy m;
    let v = *r;
    destroy b;
    0
}
