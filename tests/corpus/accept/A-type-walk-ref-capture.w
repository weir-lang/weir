// corpus.md §5.K.43 A-type-walk-ref-capture ✅ value 1: ten structs each holding a `Ref` to every other, captured by a closure: each type walk enters a (query, instance) pair once (decision 7276)
// `spikes/r7100-index-walks/stress.py` kind `ref`, use `capture`, at n = 10, the smallest n master 6a3eca4b5 did not check in 10 s: `carries_borrow` walked every path through the declarations, cutting only on its own path. Entered once per (query, instance), it checks in milliseconds.
//~ OUTCOME value 1
struct T0: destruct { v: Int, f1: Ref[heap] T1, f2: Ref[heap] T2, f3: Ref[heap] T3, f4: Ref[heap] T4, f5: Ref[heap] T5, f6: Ref[heap] T6, f7: Ref[heap] T7, f8: Ref[heap] T8, f9: Ref[heap] T9 }
struct T1: destruct { v: Int, f0: Ref[heap] T0, f2: Ref[heap] T2, f3: Ref[heap] T3, f4: Ref[heap] T4, f5: Ref[heap] T5, f6: Ref[heap] T6, f7: Ref[heap] T7, f8: Ref[heap] T8, f9: Ref[heap] T9 }
struct T2: destruct { v: Int, f0: Ref[heap] T0, f1: Ref[heap] T1, f3: Ref[heap] T3, f4: Ref[heap] T4, f5: Ref[heap] T5, f6: Ref[heap] T6, f7: Ref[heap] T7, f8: Ref[heap] T8, f9: Ref[heap] T9 }
struct T3: destruct { v: Int, f0: Ref[heap] T0, f1: Ref[heap] T1, f2: Ref[heap] T2, f4: Ref[heap] T4, f5: Ref[heap] T5, f6: Ref[heap] T6, f7: Ref[heap] T7, f8: Ref[heap] T8, f9: Ref[heap] T9 }
struct T4: destruct { v: Int, f0: Ref[heap] T0, f1: Ref[heap] T1, f2: Ref[heap] T2, f3: Ref[heap] T3, f5: Ref[heap] T5, f6: Ref[heap] T6, f7: Ref[heap] T7, f8: Ref[heap] T8, f9: Ref[heap] T9 }
struct T5: destruct { v: Int, f0: Ref[heap] T0, f1: Ref[heap] T1, f2: Ref[heap] T2, f3: Ref[heap] T3, f4: Ref[heap] T4, f6: Ref[heap] T6, f7: Ref[heap] T7, f8: Ref[heap] T8, f9: Ref[heap] T9 }
struct T6: destruct { v: Int, f0: Ref[heap] T0, f1: Ref[heap] T1, f2: Ref[heap] T2, f3: Ref[heap] T3, f4: Ref[heap] T4, f5: Ref[heap] T5, f7: Ref[heap] T7, f8: Ref[heap] T8, f9: Ref[heap] T9 }
struct T7: destruct { v: Int, f0: Ref[heap] T0, f1: Ref[heap] T1, f2: Ref[heap] T2, f3: Ref[heap] T3, f4: Ref[heap] T4, f5: Ref[heap] T5, f6: Ref[heap] T6, f8: Ref[heap] T8, f9: Ref[heap] T9 }
struct T8: destruct { v: Int, f0: Ref[heap] T0, f1: Ref[heap] T1, f2: Ref[heap] T2, f3: Ref[heap] T3, f4: Ref[heap] T4, f5: Ref[heap] T5, f6: Ref[heap] T6, f7: Ref[heap] T7, f9: Ref[heap] T9 }
struct T9: destruct { v: Int, f0: Ref[heap] T0, f1: Ref[heap] T1, f2: Ref[heap] T2, f3: Ref[heap] T3, f4: Ref[heap] T4, f5: Ref[heap] T5, f6: Ref[heap] T6, f7: Ref[heap] T7, f8: Ref[heap] T8 }
fn u(x: &T0) -> Int { let c = || -> Int { let y = x; 5 }; c() }
fn main() -> Int { 1 }
