// corpus.md §5.L.4 R-guard-replace-use-after ❌ R-Loan
// As R-guard-replace-then-use, with `r` read after the `Catch`: the abort path that ran the guard carries the loan's end to the code after it (decision 703).
//~ ERROR R-Loan @14
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[a: Alloc, f: Free]() -> Int {
    let b = new[a] P { x: 1 };
    let s = 0;
    let r = &s;
    with c = Catch {
        { r = &b.x; c.throw("x") } on_abort { let m = replace(&mut b, new[a] P { x: 2 }); destroy m; () };
    };
    let v = *r;
    destroy b;
    0
}
