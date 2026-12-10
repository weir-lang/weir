// corpus.md §5.K.195 A-mut3894-atomic-fetch-bitwise-values ✅ R-AtomicOrd: A-atomic-fetch-bitwise with operands on which `&`, `|` and `^` all differ: `fetch_and`, `fetch_or`, `fetch_xor` of `0b1010` on a cell holding `0b1100`, one fresh cell per operation, store 8, 14 and 6 on an `Int` cell and on a `u8` cell; a `Bool` cell holding `true` takes `fetch_and(false)` to `false` and another `fetch_or(true)` then `fetch_or(false)`, staying `true` (decision 3894)
// Kills the interpreter's `atomic_op` with the `Int` arm of `FetchAnd`, `FetchOr` or `FetchXor` deleted, or any of the `Int`, fixed-width and `Bool` arms' `&`, `|`, `^` replaced by another. The digits read `xor or and` for `Int` (60000 + 1400 + 8 = 61408), the same for `u8` times 10^6, then the `Bool` bits (`and`, `or` after one, `or` after two: 0, 2, 4) times 10^12: 6061408061408, natively too.
//~ OUTCOME value 6061408061408
//~ EVERY value 6061408061408
fn bit(b: Bool) -> Int {
    if b { 1 } else { 0 }
}

fn main() -> Int {
    let ia = atomic(12);
    let io = atomic(12);
    let ix = atomic(12);
    let _ = fetch_and(&ia, 10, SeqCst);
    let _ = fetch_or(&io, 10, AcqRel);
    let _ = fetch_xor(&ix, 10, Relaxed);
    let int = atomic_load(&ia, SeqCst) +% 100 *% atomic_load(&io, SeqCst) +% 10000 *% atomic_load(&ix, SeqCst);
    let fa = atomic(12u8);
    let fo = atomic(12u8);
    let fx = atomic(12u8);
    let _ = fetch_and(&fa, 10u8, SeqCst);
    let _ = fetch_or(&fo, 10u8, Release);
    let _ = fetch_xor(&fx, 10u8, Acquire);
    let fixed = from<u8, Int>(atomic_load(&fa, SeqCst)) +% 100 *% from<u8, Int>(atomic_load(&fo, SeqCst)) +% 10000 *% from<u8, Int>(atomic_load(&fx, SeqCst));
    let ba = atomic(true);
    let _ = fetch_and(&ba, false, SeqCst);
    let bo = atomic(true);
    let _ = fetch_or(&bo, true, SeqCst);
    let mid = fetch_or(&bo, false, SeqCst);
    let bools = bit(atomic_load(&ba, SeqCst)) +% 2 *% bit(mid) +% 4 *% bit(atomic_load(&bo, SeqCst));
    int +% 1000000 *% fixed +% 1000000000000 *% bools
}
