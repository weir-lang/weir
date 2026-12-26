// corpus.md §5.K.207 R-init-guard-reads-what-is-set-after ❌ R-Init: the guard ends `q`, which the code it is around sets only after the call that aborts
// Found by the fuzzer, beside the self-hosted check. A-guard-consumes-linear-made-inside is the same where `q` is set by then.
//~ ERROR R-Init @9
//~ UNCHECKED ill-formed
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn f[t: Throw]() -> Unit { t.throw("a") }
fn g[t: Throw]() -> Int {
    let q: Queue[Unit, once] = uninit;
    { f[t](); q = queue(); f[t]() } on_abort { drop_empty(q) };
    drop_empty(q);
    0
}
fn main() -> Int { with t = Catch { g[t]() } }
