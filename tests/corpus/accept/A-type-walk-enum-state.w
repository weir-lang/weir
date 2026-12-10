// corpus.md §5.K.43 A-type-walk-enum-state ✅ value 1: ten enums each with a payload borrowing every other, behind a handler state field: each type walk enters a (query, instance) pair once (decision 7276)
// `spikes/r7100-index-walks/stress.py` kind `enum`, use `state`, at n = 10, the smallest n master 6a3eca4b5 did not check in 10 s: `interior_mut_borrow` walked every path through the declarations, cutting only on its own path. Entered once per (query, instance), it checks in milliseconds.
//~ OUTCOME value 1
enum T0: forget { N0, V0_1(&T1), V0_2(&T2), V0_3(&T3), V0_4(&T4), V0_5(&T5), V0_6(&T6), V0_7(&T7), V0_8(&T8), V0_9(&T9) }
enum T1: forget { N1, V1_0(&T0), V1_2(&T2), V1_3(&T3), V1_4(&T4), V1_5(&T5), V1_6(&T6), V1_7(&T7), V1_8(&T8), V1_9(&T9) }
enum T2: forget { N2, V2_0(&T0), V2_1(&T1), V2_3(&T3), V2_4(&T4), V2_5(&T5), V2_6(&T6), V2_7(&T7), V2_8(&T8), V2_9(&T9) }
enum T3: forget { N3, V3_0(&T0), V3_1(&T1), V3_2(&T2), V3_4(&T4), V3_5(&T5), V3_6(&T6), V3_7(&T7), V3_8(&T8), V3_9(&T9) }
enum T4: forget { N4, V4_0(&T0), V4_1(&T1), V4_2(&T2), V4_3(&T3), V4_5(&T5), V4_6(&T6), V4_7(&T7), V4_8(&T8), V4_9(&T9) }
enum T5: forget { N5, V5_0(&T0), V5_1(&T1), V5_2(&T2), V5_3(&T3), V5_4(&T4), V5_6(&T6), V5_7(&T7), V5_8(&T8), V5_9(&T9) }
enum T6: forget { N6, V6_0(&T0), V6_1(&T1), V6_2(&T2), V6_3(&T3), V6_4(&T4), V6_5(&T5), V6_7(&T7), V6_8(&T8), V6_9(&T9) }
enum T7: forget { N7, V7_0(&T0), V7_1(&T1), V7_2(&T2), V7_3(&T3), V7_4(&T4), V7_5(&T5), V7_6(&T6), V7_8(&T8), V7_9(&T9) }
enum T8: forget { N8, V8_0(&T0), V8_1(&T1), V8_2(&T2), V8_3(&T3), V8_4(&T4), V8_5(&T5), V8_6(&T6), V8_7(&T7), V8_9(&T9) }
enum T9: forget { N9, V9_0(&T0), V9_1(&T1), V9_2(&T2), V9_3(&T3), V9_4(&T4), V9_5(&T5), V9_6(&T6), V9_7(&T7), V9_8(&T8) }
effect Rd { tail op peek() -> Int; }
handler H(r: &T0) for Rd { tail peek() { 5 } }
fn u(x: &T0) -> Int { with h = H(x) { h.peek() } }
fn main() -> Int { 1 }
