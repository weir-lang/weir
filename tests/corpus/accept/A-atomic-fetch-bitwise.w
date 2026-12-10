// corpus.md §5.V A-atomic-fetch-bitwise ✅ R-AtomicOrd: `fetch_or`, `fetch_and`, `fetch_xor` on a `u8` cell and on a `Bool` cell return the old value and store the bitwise result, at every ordering; `compare_exchange_weak` succeeds when the cell holds `old` (the interpreter never fails it spuriously) and fails with the current value when it does not (decision 3883)
// `12 | 3 = 15`, `15 & 10 = 10`, `10 ^ 15 = 5`; the flag goes `false → true → false`; the weak CAS stores 41, then fails reading 41. `12 + 15 + 10 + 5 + 1 + 0 + 41 + 41 = 125`, natively too.
//~ OUTCOME value 125
//~ EVERY value 125
fn bit(b: Bool) -> Int {
    if b { 1 } else { 0 }
}

fn main() -> Int {
    let at = atomic(12u8);
    let o1 = fetch_or(&at, 3u8, SeqCst);
    let o2 = fetch_and(&at, 10u8, AcqRel);
    let o3 = fetch_xor(&at, 15u8, Relaxed);
    let last = atomic_load(&at, Acquire);
    let flag = atomic(false);
    let f1 = fetch_or(&flag, true, Release);
    let f2 = fetch_xor(&flag, true, Acquire);
    let f3 = fetch_and(&flag, true, SeqCst);
    let ai = atomic(40);
    let w1 = match compare_exchange_weak(&ai, 40, 41, AcqRel, Acquire) { Ok(x) => x +% 1, Err(_) => 0 };
    let w2 = match compare_exchange_weak(&ai, 40, 42, SeqCst, Relaxed) { Ok(_) => 0, Err(x) => x };
    from<u8, Int>(o1) +% from<u8, Int>(o2) +% from<u8, Int>(o3) +% from<u8, Int>(last) +% bit(f2) +% bit(f1) +% bit(f3) +% w1 +% w2
}
