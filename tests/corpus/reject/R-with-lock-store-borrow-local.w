// corpus.md §5.W.13 R-with-lock-store-borrow-local ❌ R-Escape: a `with_lock` callback stores a block-local borrow into the payload of a mutex that outlives the block
// The callback's store through its `&mut` parameter lands in `m`'s payload, so `m` holds the borrow of `y` past `y`'s block (decision 658).
//~ ERROR R-Escape @7
//~ UNCHECKED violation borrow-liveness
fn main[l: Lock]() -> Int {
    let a = 1; let m = mutex(&a);
    { let y = 2; l.with_lock(&m, |c: &mut &Int| -> Unit { *c = &y }) };
    let v = l.with_lock(&m, |c: &mut &Int| -> Int { **c });
    destroy m;
    v
}
