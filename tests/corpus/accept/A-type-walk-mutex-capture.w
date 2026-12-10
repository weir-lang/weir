// corpus.md §5.K.43 A-type-walk-mutex-capture ✅ value 1: ten structs each holding a shared borrow of a `Mutex` of every other, captured by a closure: each type walk enters a (query, instance) pair once (decision 7276)
// `spikes/r7100-index-walks/stress.py` kind `mutex`, use `capture`, at n = 10, the smallest n master 6a3eca4b5 did not check in 10 s: `may_write` walked every path through the declarations, cutting only on its own path. Entered once per (query, instance), it checks in milliseconds.
//~ OUTCOME value 1
struct T0: destruct { v: Int, f1: &Mutex[T1], f2: &Mutex[T2], f3: &Mutex[T3], f4: &Mutex[T4], f5: &Mutex[T5], f6: &Mutex[T6], f7: &Mutex[T7], f8: &Mutex[T8], f9: &Mutex[T9] }
struct T1: destruct { v: Int, f0: &Mutex[T0], f2: &Mutex[T2], f3: &Mutex[T3], f4: &Mutex[T4], f5: &Mutex[T5], f6: &Mutex[T6], f7: &Mutex[T7], f8: &Mutex[T8], f9: &Mutex[T9] }
struct T2: destruct { v: Int, f0: &Mutex[T0], f1: &Mutex[T1], f3: &Mutex[T3], f4: &Mutex[T4], f5: &Mutex[T5], f6: &Mutex[T6], f7: &Mutex[T7], f8: &Mutex[T8], f9: &Mutex[T9] }
struct T3: destruct { v: Int, f0: &Mutex[T0], f1: &Mutex[T1], f2: &Mutex[T2], f4: &Mutex[T4], f5: &Mutex[T5], f6: &Mutex[T6], f7: &Mutex[T7], f8: &Mutex[T8], f9: &Mutex[T9] }
struct T4: destruct { v: Int, f0: &Mutex[T0], f1: &Mutex[T1], f2: &Mutex[T2], f3: &Mutex[T3], f5: &Mutex[T5], f6: &Mutex[T6], f7: &Mutex[T7], f8: &Mutex[T8], f9: &Mutex[T9] }
struct T5: destruct { v: Int, f0: &Mutex[T0], f1: &Mutex[T1], f2: &Mutex[T2], f3: &Mutex[T3], f4: &Mutex[T4], f6: &Mutex[T6], f7: &Mutex[T7], f8: &Mutex[T8], f9: &Mutex[T9] }
struct T6: destruct { v: Int, f0: &Mutex[T0], f1: &Mutex[T1], f2: &Mutex[T2], f3: &Mutex[T3], f4: &Mutex[T4], f5: &Mutex[T5], f7: &Mutex[T7], f8: &Mutex[T8], f9: &Mutex[T9] }
struct T7: destruct { v: Int, f0: &Mutex[T0], f1: &Mutex[T1], f2: &Mutex[T2], f3: &Mutex[T3], f4: &Mutex[T4], f5: &Mutex[T5], f6: &Mutex[T6], f8: &Mutex[T8], f9: &Mutex[T9] }
struct T8: destruct { v: Int, f0: &Mutex[T0], f1: &Mutex[T1], f2: &Mutex[T2], f3: &Mutex[T3], f4: &Mutex[T4], f5: &Mutex[T5], f6: &Mutex[T6], f7: &Mutex[T7], f9: &Mutex[T9] }
struct T9: destruct { v: Int, f0: &Mutex[T0], f1: &Mutex[T1], f2: &Mutex[T2], f3: &Mutex[T3], f4: &Mutex[T4], f5: &Mutex[T5], f6: &Mutex[T6], f7: &Mutex[T7], f8: &Mutex[T8] }
fn u(x: &T0) -> Int { let c = || -> Int { let y = x; 5 }; c() }
fn main() -> Int { 1 }
