// corpus.md §5.L.4 A-guard-block-local-restored-kernel ✅ The guarded block's borrow of its own local is replaced before it may abort
// R-guard-block-local-then-use-kernel's neighbour: `r` borrows the outer `p` again before the abort, so the guard reads through a live local (decision 327).
//~ OUTCOME value ()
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
            peek(*r);
            r = &p;
            if coin() { c.throw("x") } else { () };
            ()
        } on_abort { peek(*r) }
    };
    ()
}
