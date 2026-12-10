// corpus.md §5.K.43 A-type-walk-boxgen-state ✅ value 1: eight generic structs each holding its argument by value and boxing every other, behind a handler state field: each type walk enters a (query, instance) pair once (decision 7276)
// `spikes/r7100-index-walks/stress.py` kind `boxgen`, use `state`, at n = 8, the smallest n master 6a3eca4b5 did not check in 10 s: `destr` walked every path through the declarations, cutting only on its own path. Entered once per (query, instance), it checks in milliseconds.
//~ OUTCOME value 1
struct T0<T>: destruct { a: T, f1: Box[heap] T1<T>, f2: Box[heap] T2<T>, f3: Box[heap] T3<T>, f4: Box[heap] T4<T>, f5: Box[heap] T5<T>, f6: Box[heap] T6<T>, f7: Box[heap] T7<T> }
struct T1<T>: destruct { a: T, f0: Box[heap] T0<T>, f2: Box[heap] T2<T>, f3: Box[heap] T3<T>, f4: Box[heap] T4<T>, f5: Box[heap] T5<T>, f6: Box[heap] T6<T>, f7: Box[heap] T7<T> }
struct T2<T>: destruct { a: T, f0: Box[heap] T0<T>, f1: Box[heap] T1<T>, f3: Box[heap] T3<T>, f4: Box[heap] T4<T>, f5: Box[heap] T5<T>, f6: Box[heap] T6<T>, f7: Box[heap] T7<T> }
struct T3<T>: destruct { a: T, f0: Box[heap] T0<T>, f1: Box[heap] T1<T>, f2: Box[heap] T2<T>, f4: Box[heap] T4<T>, f5: Box[heap] T5<T>, f6: Box[heap] T6<T>, f7: Box[heap] T7<T> }
struct T4<T>: destruct { a: T, f0: Box[heap] T0<T>, f1: Box[heap] T1<T>, f2: Box[heap] T2<T>, f3: Box[heap] T3<T>, f5: Box[heap] T5<T>, f6: Box[heap] T6<T>, f7: Box[heap] T7<T> }
struct T5<T>: destruct { a: T, f0: Box[heap] T0<T>, f1: Box[heap] T1<T>, f2: Box[heap] T2<T>, f3: Box[heap] T3<T>, f4: Box[heap] T4<T>, f6: Box[heap] T6<T>, f7: Box[heap] T7<T> }
struct T6<T>: destruct { a: T, f0: Box[heap] T0<T>, f1: Box[heap] T1<T>, f2: Box[heap] T2<T>, f3: Box[heap] T3<T>, f4: Box[heap] T4<T>, f5: Box[heap] T5<T>, f7: Box[heap] T7<T> }
struct T7<T>: destruct { a: T, f0: Box[heap] T0<T>, f1: Box[heap] T1<T>, f2: Box[heap] T2<T>, f3: Box[heap] T3<T>, f4: Box[heap] T4<T>, f5: Box[heap] T5<T>, f6: Box[heap] T6<T> }
effect Rd { tail op peek() -> Int; }
handler H(r: &T0<Int>) for Rd { tail peek() { 5 } }
fn u(x: &T0<Int>) -> Int { with h = H(x) { h.peek() } }
fn main() -> Int { 1 }
