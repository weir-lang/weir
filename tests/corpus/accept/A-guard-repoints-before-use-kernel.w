// corpus.md §5.L.4 A-guard-repoints-before-use-kernel ✅ R-Escape: A-guard-repoints-before-use inside the kernel fragment (`unwind` of `KW.check`, `just model-diff`): the guarded block moves `b`, which `r` borrows, and may abort; the guard re-points `r` at `s2` before reading it
// The guard only assigns `r` before reading it, so `r` is not among the locals whose dependencies an abort's guard needs (decision 836). Value ().
//~ OUTCOME value ()
struct S: forget {}
handler Catch for Throw { raise throw(m: Str) { () } }
fn peek(x: &S) -> Unit { () }
fn main() -> Unit {
    let b = S {};
    let s2 = S {};
    let r = &s2;
    with c = Catch { { r = &b; let d = b; c.throw("x") } on_abort { r = &s2; peek(r) } };
    ()
}
