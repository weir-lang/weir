// corpus.md §5.K.43 A-type-walk-boxglue-destroy ✅ value 1: `boxgen` with drop glue consuming a linear field, destroyed in a `within realtime` block: each type walk enters a (query, instance) pair once (decision 7276)
// `spikes/r7100-index-walks/stress.py` kind `boxglue`, use `destroy`, at n = 8, the smallest n master 6a3eca4b5 did not check in 10 s: `destr`'s question whether the glue consumes each field (decision 7277) walked every path through the declarations, cutting only on its own path. Entered once per (query, instance), it checks in milliseconds.
//~ OUTCOME value 1
struct L: linear { v: Int }
struct T0<T>: destruct { a: T, l: L, f1: Box[heap] T1<T>, f2: Box[heap] T2<T>, f3: Box[heap] T3<T>, f4: Box[heap] T4<T>, f5: Box[heap] T5<T>, f6: Box[heap] T6<T>, f7: Box[heap] T7<T> } drop { let l = self.l; discard l }
struct T1<T>: destruct { a: T, l: L, f0: Box[heap] T0<T>, f2: Box[heap] T2<T>, f3: Box[heap] T3<T>, f4: Box[heap] T4<T>, f5: Box[heap] T5<T>, f6: Box[heap] T6<T>, f7: Box[heap] T7<T> } drop { let l = self.l; discard l }
struct T2<T>: destruct { a: T, l: L, f0: Box[heap] T0<T>, f1: Box[heap] T1<T>, f3: Box[heap] T3<T>, f4: Box[heap] T4<T>, f5: Box[heap] T5<T>, f6: Box[heap] T6<T>, f7: Box[heap] T7<T> } drop { let l = self.l; discard l }
struct T3<T>: destruct { a: T, l: L, f0: Box[heap] T0<T>, f1: Box[heap] T1<T>, f2: Box[heap] T2<T>, f4: Box[heap] T4<T>, f5: Box[heap] T5<T>, f6: Box[heap] T6<T>, f7: Box[heap] T7<T> } drop { let l = self.l; discard l }
struct T4<T>: destruct { a: T, l: L, f0: Box[heap] T0<T>, f1: Box[heap] T1<T>, f2: Box[heap] T2<T>, f3: Box[heap] T3<T>, f5: Box[heap] T5<T>, f6: Box[heap] T6<T>, f7: Box[heap] T7<T> } drop { let l = self.l; discard l }
struct T5<T>: destruct { a: T, l: L, f0: Box[heap] T0<T>, f1: Box[heap] T1<T>, f2: Box[heap] T2<T>, f3: Box[heap] T3<T>, f4: Box[heap] T4<T>, f6: Box[heap] T6<T>, f7: Box[heap] T7<T> } drop { let l = self.l; discard l }
struct T6<T>: destruct { a: T, l: L, f0: Box[heap] T0<T>, f1: Box[heap] T1<T>, f2: Box[heap] T2<T>, f3: Box[heap] T3<T>, f4: Box[heap] T4<T>, f5: Box[heap] T5<T>, f7: Box[heap] T7<T> } drop { let l = self.l; discard l }
struct T7<T>: destruct { a: T, l: L, f0: Box[heap] T0<T>, f1: Box[heap] T1<T>, f2: Box[heap] T2<T>, f3: Box[heap] T3<T>, f4: Box[heap] T4<T>, f5: Box[heap] T5<T>, f6: Box[heap] T6<T> } drop { let l = self.l; discard l }
fn u[fr: Free[heap]](x: T0<Int>) -> Unit { within realtime { destroy[fr] x } }
fn main() -> Int { 1 }
