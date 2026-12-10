// corpus.md §5.K.195 R-mut3894-cas-new-value ❌ W-Type: the new value of `compare_exchange` and `compare_exchange_weak` is checked against the cell's element type like the expected one: a `Bool` stored into an `Atomic[Int]` is refused (the interpreter, run unchecked, finds the operand ill-formed) (decision 3894)
// Kills `check_atomic_op`'s arm `AtomicOp::CompareExchange | AtomicOp::CompareExchangeWeak` deleted from the operand count, which checked only the cell and the expected value and left the new one unchecked.
//~ ERROR W-Type @8
//~ ERROR W-Type @9
//~ UNCHECKED ill-formed
fn main() -> Int {
    let a = atomic(40);
    let r = match compare_exchange(&a, 40, true, SeqCst, Relaxed) { Ok(_) => 1, Err(_) => 0 };
    let w = match compare_exchange_weak(&a, 1, false, SeqCst, Relaxed) { Ok(_) => 1, Err(_) => 0 };
    fetch_add(&a, 1, SeqCst) +% r +% w
}
