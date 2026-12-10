// corpus.md §5.K.62 R-closure-abort-store-caller-guard ❌ R-Loan: a closure stores `&b.x` into captured `r` and throws; the guard around its call replaces `b` and reads `*r`
// The call took its A edge before it applied the closure's summary (decision 435), so the abort path that runs the guard held `r` as before the call, borrowing `s`: the guard's `*r` read the box it had just destroyed. The summary's stores now land before the call's edges are taken, so that path holds the loan of `b` the body stored, which `replace(&mut b, …)` ends (decision 725). Accepted at c13cfa0e. Object-liveness monitor.
//~ ERROR R-Loan @13
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn main[a: Alloc]() -> Int {
    let b = new[a] P { x: 1 };
    let s = 0;
    let r = &s;
    let v = with c = Catch {
        let f = || -> Unit { let o = replace(&mut r, &b.x); forget o; c.throw("x") };
        { f() } on_abort { let m = replace(&mut b, new[a] P { x: 2 }); destroy m; let w = *r; forget w; };
        1
    };
    destroy b;
    v
}
