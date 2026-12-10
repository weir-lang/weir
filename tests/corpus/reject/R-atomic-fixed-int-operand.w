// corpus.md §5.K.33 R-atomic-fixed-int-operand ❌ W-Type: an `Int` operand of `atomic<u8>` is a type error; unchecked, the cell is a wrapping `u8`
// (kills `src/interp/sync.rs:90:13: delete match arm (Value::Int(n), Some(AtomicElem::Fixed(it))) in M<'a, 'p, 't>::to_atomic_val`, `src/interp/sync.rs:121:21: delete match arm Ty::Fixed(it) in M<'a, 'p, 't>::atomic_op`) The cell takes its element type from `atomic<u8>`'s type argument and wraps the `Int` 300 to 44, so the `u8` `fetch_add` and load see 45 (outcome).
//~ ERROR W-Type @7
//~ UNCHECKED outcome
fn main() -> Int {
    let n = 300;
    let a = atomic<u8>(n);
    let p = fetch_add(&a, 1u8, SeqCst);
    let v = atomic_load(&a, SeqCst);
    if v == 45u8 { 1 } else { 2 }
}
