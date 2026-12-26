// corpus.md §5.K.207 R-explicit-drop-guard-sets-over-a-value ❌ W-ExplicitDrop: the guard sets `q`, which holds a queue by the time the call aborts
// What a guard finds of storage that the code it is around sets is judged at each abort (R-OnAbort clause 7).
//~ ERROR W-ExplicitDrop @9
//~ UNCHECKED violation linear
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn f[t: Throw]() -> Unit { t.throw("a") }
fn g[t: Throw]() -> Int {
    let q: Queue[Unit, once] = uninit;
    { q = queue(); f[t]() } on_abort { q = queue(); drop_empty(q) };
    drop_empty(q);
    0
}
fn main() -> Int { with t = Catch { g[t]() } }
