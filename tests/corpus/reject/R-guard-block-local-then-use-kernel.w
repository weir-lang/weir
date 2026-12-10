// corpus.md §5.L.4 R-guard-block-local-then-use-kernel ❌ R-Escape
// The guarded block stores a borrow of its own `q` (which borrows its own `x`) into `r` and may abort before it stores another; the abort ends that block before it runs the guard, which reads through `r`. Weir's `unwind` ends the guarded expression's block locals (`GuardFrame::depth`) before asking what the guard's names lost; the model's `guardLost` did not, so `KW.check` accepted it (decisions 320, 327).
//~ ERROR R-Escape @17
//~ UNCHECKED violation borrow-liveness
struct S: forget {}
handler Catch for Throw { raise throw(m: Str) { () } }
fn peek(x: &S) -> Unit { () }
fn main() -> Unit {
    with c = Catch {
        let s0 = S {};
        let p = &s0;
        let r = &p;
        {
            let x = S {};
            let q = &x;
            r = &q;
            if coin() { c.throw("x") } else { () };
            r = &p;
            ()
        } on_abort { peek(*r) }
    };
    ()
}
