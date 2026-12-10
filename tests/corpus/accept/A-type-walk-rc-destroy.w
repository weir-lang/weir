// corpus.md §5.K.43 A-type-walk-rc-destroy ✅ value 1: ten structs each holding an `Rc` of every other, destroyed in a `within realtime` block: each type walk enters a (query, instance) pair once (decision 7276)
// `spikes/r7100-index-walks/stress.py` kind `rc`, use `destroy`, at n = 10, the smallest n master 6a3eca4b5 did not check in 10 s: `carries_borrow` and the drop row (`drop_row_in`) walked every path through the declarations, cutting only on its own path. Entered once per (query, instance), it checks in milliseconds.
//~ OUTCOME value 1
struct T0: destruct { v: Int, f1: Rc[heap] T1, f2: Rc[heap] T2, f3: Rc[heap] T3, f4: Rc[heap] T4, f5: Rc[heap] T5, f6: Rc[heap] T6, f7: Rc[heap] T7, f8: Rc[heap] T8, f9: Rc[heap] T9 }
struct T1: destruct { v: Int, f0: Rc[heap] T0, f2: Rc[heap] T2, f3: Rc[heap] T3, f4: Rc[heap] T4, f5: Rc[heap] T5, f6: Rc[heap] T6, f7: Rc[heap] T7, f8: Rc[heap] T8, f9: Rc[heap] T9 }
struct T2: destruct { v: Int, f0: Rc[heap] T0, f1: Rc[heap] T1, f3: Rc[heap] T3, f4: Rc[heap] T4, f5: Rc[heap] T5, f6: Rc[heap] T6, f7: Rc[heap] T7, f8: Rc[heap] T8, f9: Rc[heap] T9 }
struct T3: destruct { v: Int, f0: Rc[heap] T0, f1: Rc[heap] T1, f2: Rc[heap] T2, f4: Rc[heap] T4, f5: Rc[heap] T5, f6: Rc[heap] T6, f7: Rc[heap] T7, f8: Rc[heap] T8, f9: Rc[heap] T9 }
struct T4: destruct { v: Int, f0: Rc[heap] T0, f1: Rc[heap] T1, f2: Rc[heap] T2, f3: Rc[heap] T3, f5: Rc[heap] T5, f6: Rc[heap] T6, f7: Rc[heap] T7, f8: Rc[heap] T8, f9: Rc[heap] T9 }
struct T5: destruct { v: Int, f0: Rc[heap] T0, f1: Rc[heap] T1, f2: Rc[heap] T2, f3: Rc[heap] T3, f4: Rc[heap] T4, f6: Rc[heap] T6, f7: Rc[heap] T7, f8: Rc[heap] T8, f9: Rc[heap] T9 }
struct T6: destruct { v: Int, f0: Rc[heap] T0, f1: Rc[heap] T1, f2: Rc[heap] T2, f3: Rc[heap] T3, f4: Rc[heap] T4, f5: Rc[heap] T5, f7: Rc[heap] T7, f8: Rc[heap] T8, f9: Rc[heap] T9 }
struct T7: destruct { v: Int, f0: Rc[heap] T0, f1: Rc[heap] T1, f2: Rc[heap] T2, f3: Rc[heap] T3, f4: Rc[heap] T4, f5: Rc[heap] T5, f6: Rc[heap] T6, f8: Rc[heap] T8, f9: Rc[heap] T9 }
struct T8: destruct { v: Int, f0: Rc[heap] T0, f1: Rc[heap] T1, f2: Rc[heap] T2, f3: Rc[heap] T3, f4: Rc[heap] T4, f5: Rc[heap] T5, f6: Rc[heap] T6, f7: Rc[heap] T7, f9: Rc[heap] T9 }
struct T9: destruct { v: Int, f0: Rc[heap] T0, f1: Rc[heap] T1, f2: Rc[heap] T2, f3: Rc[heap] T3, f4: Rc[heap] T4, f5: Rc[heap] T5, f6: Rc[heap] T6, f7: Rc[heap] T7, f8: Rc[heap] T8 }
fn u[fr: Free[heap]](x: T0) -> Unit { within realtime { destroy[fr] x } }
fn main() -> Int { 1 }
