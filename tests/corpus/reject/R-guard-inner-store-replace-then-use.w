// corpus.md §5.L.4 R-guard-inner-store-replace-then-use ❌ R-Loan
// As R-guard-inner-store-replace-use-after, with `r` read in the outer guard after its `replace` (decision 709).
//~ ERROR R-Loan @12
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[a: Alloc, f: Free]() -> Int {
    let b = new[a] P { x: 1 };
    let s = 0;
    let r = &s;
    with c = Catch {
        c.throw("x") on_abort { r = &b.x; } on_abort { let m = replace(&mut b, new[a] P { x: 2 }); destroy m; let v = *r; () };
    };
    destroy b;
    0
}
