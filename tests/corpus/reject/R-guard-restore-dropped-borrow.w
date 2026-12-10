// corpus.md §5.K.21 R-guard-restore-dropped-borrow ❌ R-Escape
// `o` borrows the body's `x` before the guard, the guarded block moves it to `y`, and the guard stores `&x` again; the abort that runs the guard unwinds `x`, so `o` dangles. A guard's stores were the origins it added to those its holder had before it, and `x` was one, so the abort path kept only `y` (decision 259). Borrow-liveness monitor.
//~ ERROR R-Escape @14
//~ UNCHECKED violation borrow-liveness
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn risky[t: Throw](x: Int) -> Int { if x > 0 { t.throw("bad") } else { x } }
fn main() -> Int {
    let y = 0;
    let o = &y;
    let v = with t = Catch {
        let x = 5;
        o = &x;
        { o = &y; risky[t](1) } on_abort {
            o = &x
        }
    };
    *o +% v
}
