// corpus.md §5.U R-break-borrow-inner ❌ R-Escape
//~ ERROR R-Escape @9
//~ UNCHECKED violation borrow-liveness

// `q = &x` inside the loop body stores a borrow of inner local `x` into outer `q`, then `break` leaves `x`'s block: the exit's held-origin check reports R-Escape at the store.
fn main() -> Int {
    let y = 1;
    let q = &y;
    loop { let x = 5; q = &x; break };
    *q
}
