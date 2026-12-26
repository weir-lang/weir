// corpus.md §5.K.208 R-forget-discarded-twice-is-one-fault-each ❌ R-Forget, W-Move: `discard` is not for a `forget` value; the second is of a value already gone, and is told of that alone (W-Move)
// Found by breaking the self-hosted check: with a mutant of `consumes` (flow.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Forget @9
//~ ERROR W-Move @10
//~ UNCHECKED violation object-liveness
struct N: forget { x: Int }
fn main() -> Int {
    let n = N { x: 1 };
    discard n;
    discard n;
    0
}
