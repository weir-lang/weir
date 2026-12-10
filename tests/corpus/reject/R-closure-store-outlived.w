// corpus.md §5.W.13 R-closure-store-outlived ❌ R-Escape: a closure stores a block-local borrow into a capture that outlives the block
// The store is applied where `keep` runs, inside the block, so `best` holds `y` past its scope.
//~ ERROR R-Escape @9
//~ UNCHECKED violation borrow-liveness
struct Best: forget { r: &Int }
fn main() -> Int {
    let x = 3;
    let best = Best { r: &x };
    let keep = |c: &Int| -> Unit { best.r = c; };
    { let y = 9; keep(&y); () };
    *best.r
}
