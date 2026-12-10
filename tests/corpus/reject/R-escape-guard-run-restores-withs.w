// corpus.md §5.K.59 R-escape-guard-run-restores-withs ❌ R-Escape: an abort to a `with` inside the guarded expression, after an abort point that ran the guard
// The guard runs at `g[t](n)`; `c.throw` after it still aborts to `Catch`, a `with` of this code, which unwinds `y` while `r` borrows it (R-Escape). Unchecked, `*r` reads `y` after its scope ended. (kills `delete ctx.withs.extend(withs); [stmt.delete_call]`)
//~ ERROR R-Escape @14
//~ UNCHECKED violation borrow-liveness
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn g[t: Throw](n: Int) -> Int { if n < 0 { t.throw("neg") } else { n } }
fn f[t: Throw](n: Int) -> Int {
    let z = 1;
    let r = &z;
    let m = {
        with c = Catch {
            g[t](n);
            let y = 5;
            r = &y;
            if n > 0 { c.throw("x") } else { () };
            r = &z;
            1
        }
    } on_abort { () };
    *r +% m
}
fn main[t: Throw]() -> Int { f[t](2) }
