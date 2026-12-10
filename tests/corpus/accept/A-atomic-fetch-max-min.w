// corpus.md §5.V A-atomic-fetch-max-min ✅ R-AtomicOrd: `fetch_max` and `fetch_min` return the old value and store the maximum or minimum, signed on an `i8` and an `Int` cell and unsigned on a `u8` cell holding the same bits, at every ordering (decision 3897)
// `s` and `u` both start as the byte `0xFF`: `fetch_max(&s, 1i8)` stores 1 (signed, `-1 < 1`), `fetch_max(&u, 1u8)` keeps 255 (unsigned). Each line's comment gives the old value and what the cell holds after; the outcome weights the k-th old value by `k` and adds the final cells weighted 11, 12, 13: `-1 + 510 + 3 + 1020 + 25 + 30 - 14 + 16 - 63 - 20 - 22 + 24 + 39 = 1547`, natively too (`atomicrmw max`/`min` on `i8` and `i64`, `umax`/`umin` on `u8`).
//~ OUTCOME value 1547
//~ EVERY value 1547
fn int8(x: i8) -> Int { from<i8, Int>(x) }
fn uint8(x: u8) -> Int { from<u8, Int>(x) }

fn main() -> Int {
    let s = atomic(0i8 -% 1i8);
    let u = atomic(255u8);
    let n = atomic(5);
    let a1 = fetch_max(&s, 1i8, Relaxed); // -1; s = 1
    let a2 = fetch_max(&u, 1u8, Acquire); // 255; u = 255
    let a3 = fetch_min(&s, 0i8 -% 2i8, Release); // 1; s = -2
    let a4 = fetch_min(&u, 2u8, AcqRel); // 255; u = 2
    let a5 = fetch_max(&n, 0 -% 7, SeqCst); // 5; n = 5
    let a6 = fetch_min(&n, 0 -% 7, Relaxed); // 5; n = -7
    let a7 = fetch_max(&s, 0i8 -% 3i8, AcqRel); // -2; s = -2
    let a8 = fetch_min(&u, 9u8, SeqCst); // 2; u = 2
    let a9 = fetch_max(&n, 3, Release); // -7; n = 3
    let a10 = fetch_min(&s, 4i8, Acquire); // -2; s = -2
    int8(a1) +% uint8(a2) *% 2 +% int8(a3) *% 3 +% uint8(a4) *% 4 +% a5 *% 5 +% a6 *% 6
        +% int8(a7) *% 7 +% uint8(a8) *% 8 +% a9 *% 9 +% int8(a10) *% 10
        +% int8(atomic_load(&s, SeqCst)) *% 11 +% uint8(atomic_load(&u, SeqCst)) *% 12
        +% atomic_load(&n, SeqCst) *% 13
}
