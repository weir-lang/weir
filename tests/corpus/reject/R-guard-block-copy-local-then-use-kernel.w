// corpus.md §5.L.4 R-guard-block-copy-local-then-use-kernel ❌ R-Escape
// R-guard-block-local-then-use-kernel with `q` a copy local: an abort ends the guarded block's `q` before the guard reads through `r`, which borrows it. A copy local is never `dead` to `lost_dep`, and the block's end, which reports what borrows it, is not on the abort path, so the guard check let it pass (hole, found by mutation on R-guard-block-local-then-use-kernel; decision 328).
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
            let q = &s0;
            r = &q;
            peek(*r);
            if coin() { c.throw("x") } else { () };
            r = &p;
            ()
        } on_abort { peek(*r) }
    };
    ()
}
