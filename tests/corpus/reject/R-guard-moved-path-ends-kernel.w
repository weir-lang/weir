// corpus.md §5.K.4 R-guard-moved-path-ends-kernel ❌ W-GuardMoved An abort whose crossed guard names a moved value is that one failure: the path, which cannot run the guard, ends nothing else
// The throw crosses a guard that names `k`, which the guarded block discarded: W-GuardMoved @12. That abort's path cannot run its guard, so it ends nothing further, and `b`, bound inside the `with` and live and unguarded there, is not also R-Edge @12 as it was until decision 3060 (R-Edge clause 5: what an abort ends is judged where its path ends it). Run unchecked, the guard uses `k` after its move.
//~ ERROR W-GuardMoved @12
//~ UNCHECKED violation object-liveness
struct Tok: linear { n: Int }
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn main() -> Int {
    let k = Tok { n: 1 };
    with c = Catch {
        let b = Tok { n: 0 };
        {
            discard k; c.throw("m")
        } on_abort { discard k; };
        discard b;
        0
    }
}
