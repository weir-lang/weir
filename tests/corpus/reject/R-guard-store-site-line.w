// corpus.md §5.K.21 R-guard-store-site-line ❌ R-Escape
// R-guard-assign-borrow-escape over several lines: the diagnostic is at the guard's store `o = &x`, the site the guard frame records for the pair, not at the guarded call (decision 259). Borrow-liveness monitor.
//~ ERROR R-Escape @13
//~ UNCHECKED violation borrow-liveness
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn risky[t: Throw](x: Int) -> Int { if x > 0 { t.throw("bad") } else { x } }
fn main() -> Int {
    let y = 0;
    let o = &y;
    let v = with t = Catch {
        let x = 5;
        risky[t](1) on_abort {
            o = &x
        }
    };
    *o +% v
}
