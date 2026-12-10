// corpus.md §5.W.8 A-init-after-abort-set ✅ R-Init: R-init-after-abort's neighbour: the local is initialised before the abort can land, so both paths into the join have it (`value 1`)
//~ OUTCOME value 1
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
fn main() -> Int {
    let x: Int = uninit;
    with t = Catch {
        x = 1;
        if coin() { t.throw("e") } else { () };
    };
    x
}
