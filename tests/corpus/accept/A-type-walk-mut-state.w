// corpus.md §5.K.43 A-type-walk-mut-state ✅ value 1: ten structs each holding an `&mut` of every other, behind a handler state field: each type walk enters a (query, instance) pair once (decision 7276)
// `spikes/r7100-index-walks/stress.py` kind `mut`, use `state`, at n = 10, the smallest n master 6a3eca4b5 did not check in 10 s: `writes_variant` walked every path through the declarations, cutting only on its own path. Entered once per (query, instance), it checks in milliseconds.
//~ OUTCOME value 1
struct T0: destruct { v: Int, f1: &mut T1, f2: &mut T2, f3: &mut T3, f4: &mut T4, f5: &mut T5, f6: &mut T6, f7: &mut T7, f8: &mut T8, f9: &mut T9 }
struct T1: destruct { v: Int, f0: &mut T0, f2: &mut T2, f3: &mut T3, f4: &mut T4, f5: &mut T5, f6: &mut T6, f7: &mut T7, f8: &mut T8, f9: &mut T9 }
struct T2: destruct { v: Int, f0: &mut T0, f1: &mut T1, f3: &mut T3, f4: &mut T4, f5: &mut T5, f6: &mut T6, f7: &mut T7, f8: &mut T8, f9: &mut T9 }
struct T3: destruct { v: Int, f0: &mut T0, f1: &mut T1, f2: &mut T2, f4: &mut T4, f5: &mut T5, f6: &mut T6, f7: &mut T7, f8: &mut T8, f9: &mut T9 }
struct T4: destruct { v: Int, f0: &mut T0, f1: &mut T1, f2: &mut T2, f3: &mut T3, f5: &mut T5, f6: &mut T6, f7: &mut T7, f8: &mut T8, f9: &mut T9 }
struct T5: destruct { v: Int, f0: &mut T0, f1: &mut T1, f2: &mut T2, f3: &mut T3, f4: &mut T4, f6: &mut T6, f7: &mut T7, f8: &mut T8, f9: &mut T9 }
struct T6: destruct { v: Int, f0: &mut T0, f1: &mut T1, f2: &mut T2, f3: &mut T3, f4: &mut T4, f5: &mut T5, f7: &mut T7, f8: &mut T8, f9: &mut T9 }
struct T7: destruct { v: Int, f0: &mut T0, f1: &mut T1, f2: &mut T2, f3: &mut T3, f4: &mut T4, f5: &mut T5, f6: &mut T6, f8: &mut T8, f9: &mut T9 }
struct T8: destruct { v: Int, f0: &mut T0, f1: &mut T1, f2: &mut T2, f3: &mut T3, f4: &mut T4, f5: &mut T5, f6: &mut T6, f7: &mut T7, f9: &mut T9 }
struct T9: destruct { v: Int, f0: &mut T0, f1: &mut T1, f2: &mut T2, f3: &mut T3, f4: &mut T4, f5: &mut T5, f6: &mut T6, f7: &mut T7, f8: &mut T8 }
effect Rd { tail op peek() -> Int; }
handler H(r: &T0) for Rd { tail peek() { 5 } }
fn u(x: &T0) -> Int { with h = H(x) { h.peek() } }
fn main() -> Int { 1 }
