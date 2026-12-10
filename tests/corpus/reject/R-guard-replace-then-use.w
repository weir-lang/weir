// corpus.md §5.L.4 R-guard-replace-then-use ❌ R-Loan
// R-guard-reinit-then-use with the guard swapping `b`'s box out by `replace` and destroying the old one: `replace(&mut b, …)` ends the loan `&b.x` that the guarded expression made `r` hold, so the guard's `*r` reads the destroyed box. The guard's own check, on the state before the guarded expression, saw no such loan; its abort paths now end it (decision 703, found by mutation: WEIR_MUT_SEED=4271, `var-rename > assign-to-replace@destroy`).
//~ ERROR R-Loan @12
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[a: Alloc, f: Free]() -> Int {
    let b = new[a] P { x: 1 };
    let s = 0;
    let r = &s;
    with c = Catch {
        { r = &b.x; c.throw("x") } on_abort { let m = replace(&mut b, new[a] P { x: 2 }); destroy m; let v = *r; () };
    };
    destroy b;
    0
}
