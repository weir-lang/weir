// corpus.md §5.K.43 A-type-walk-shared-param ✅ value 1: ten structs each holding a shared borrow of every other, as a parameter's pointee: each type walk enters a (query, instance) pair once (decision 7276)
// `spikes/r7100-index-walks/stress.py` kind `shared`, use `param`, at n = 10, the smallest n master 6a3eca4b5 did not check in 10 s: `interior_mut_borrow` walked every path through the declarations, cutting only on its own path. Entered once per (query, instance), it checks in milliseconds.
//~ OUTCOME value 1
struct T0: destruct { v: Int, f1: &T1, f2: &T2, f3: &T3, f4: &T4, f5: &T5, f6: &T6, f7: &T7, f8: &T8, f9: &T9 }
struct T1: destruct { v: Int, f0: &T0, f2: &T2, f3: &T3, f4: &T4, f5: &T5, f6: &T6, f7: &T7, f8: &T8, f9: &T9 }
struct T2: destruct { v: Int, f0: &T0, f1: &T1, f3: &T3, f4: &T4, f5: &T5, f6: &T6, f7: &T7, f8: &T8, f9: &T9 }
struct T3: destruct { v: Int, f0: &T0, f1: &T1, f2: &T2, f4: &T4, f5: &T5, f6: &T6, f7: &T7, f8: &T8, f9: &T9 }
struct T4: destruct { v: Int, f0: &T0, f1: &T1, f2: &T2, f3: &T3, f5: &T5, f6: &T6, f7: &T7, f8: &T8, f9: &T9 }
struct T5: destruct { v: Int, f0: &T0, f1: &T1, f2: &T2, f3: &T3, f4: &T4, f6: &T6, f7: &T7, f8: &T8, f9: &T9 }
struct T6: destruct { v: Int, f0: &T0, f1: &T1, f2: &T2, f3: &T3, f4: &T4, f5: &T5, f7: &T7, f8: &T8, f9: &T9 }
struct T7: destruct { v: Int, f0: &T0, f1: &T1, f2: &T2, f3: &T3, f4: &T4, f5: &T5, f6: &T6, f8: &T8, f9: &T9 }
struct T8: destruct { v: Int, f0: &T0, f1: &T1, f2: &T2, f3: &T3, f4: &T4, f5: &T5, f6: &T6, f7: &T7, f9: &T9 }
struct T9: destruct { v: Int, f0: &T0, f1: &T1, f2: &T2, f3: &T3, f4: &T4, f5: &T5, f6: &T6, f7: &T7, f8: &T8 }
fn u(x: &T0) -> Int { 5 }
fn main() -> Int { 1 }
