// corpus.md §5.K.63 A-closure-abort-ends-loan-normal-read ✅ W-ClosureBorrow: a closure stores `&b.x` into captured `r` and, only on the abort path of a throw, its guard replaces `b`; `f(false)` returns and `*r` is read in the `with`
// The summary projected the body's stores over its normal end and every abort out of it into one set, applied to both continuations of the call, so the normal return held the loan's dead generation the guard leaves and `*r` was R-Loan (decision 725, *Precision*). Each continuation now takes its own exits' projection: the call's A edges what the body's aborts leave in `r` (the dead generation), its return what its end leaves (the live loan of `b`). `*r` reads `b.x` (value 1).
//~ OUTCOME value 1
struct P: forget { x: Int }
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn main[a: Alloc]() -> Int {
    let b = new[a] P { x: 1 };
    let s = 0;
    let r = &s;
    let v = with c = Catch {
        let f = |k: Bool| -> Unit {
            let o = replace(&mut r, &b.x); forget o;
            if k {
                c.throw("x") on_abort { let m = replace(&mut b, new[a] P { x: 2 }); destroy m; }
            } else { () }
        };
        f(false);
        *r
    };
    destroy b;
    v
}
