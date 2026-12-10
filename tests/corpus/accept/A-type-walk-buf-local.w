// corpus.md §5.K.43 A-type-walk-buf-local ✅ value 1: ten structs each holding a `Buf` of every other, as a local's pointee: each type walk enters a (query, instance) pair once (decision 7276)
// `spikes/r7100-index-walks/stress.py` kind `buf`, use `local`, at n = 10, the smallest n master 6a3eca4b5 did not check in 10 s: `carries_borrow` walked every path through the declarations, cutting only on its own path. Entered once per (query, instance), it checks in milliseconds.
//~ OUTCOME value 1
use std::buf::{Buf};
struct T0: destruct { v: Int, f1: Buf<T1>[heap], f2: Buf<T2>[heap], f3: Buf<T3>[heap], f4: Buf<T4>[heap], f5: Buf<T5>[heap], f6: Buf<T6>[heap], f7: Buf<T7>[heap], f8: Buf<T8>[heap], f9: Buf<T9>[heap] }
struct T1: destruct { v: Int, f0: Buf<T0>[heap], f2: Buf<T2>[heap], f3: Buf<T3>[heap], f4: Buf<T4>[heap], f5: Buf<T5>[heap], f6: Buf<T6>[heap], f7: Buf<T7>[heap], f8: Buf<T8>[heap], f9: Buf<T9>[heap] }
struct T2: destruct { v: Int, f0: Buf<T0>[heap], f1: Buf<T1>[heap], f3: Buf<T3>[heap], f4: Buf<T4>[heap], f5: Buf<T5>[heap], f6: Buf<T6>[heap], f7: Buf<T7>[heap], f8: Buf<T8>[heap], f9: Buf<T9>[heap] }
struct T3: destruct { v: Int, f0: Buf<T0>[heap], f1: Buf<T1>[heap], f2: Buf<T2>[heap], f4: Buf<T4>[heap], f5: Buf<T5>[heap], f6: Buf<T6>[heap], f7: Buf<T7>[heap], f8: Buf<T8>[heap], f9: Buf<T9>[heap] }
struct T4: destruct { v: Int, f0: Buf<T0>[heap], f1: Buf<T1>[heap], f2: Buf<T2>[heap], f3: Buf<T3>[heap], f5: Buf<T5>[heap], f6: Buf<T6>[heap], f7: Buf<T7>[heap], f8: Buf<T8>[heap], f9: Buf<T9>[heap] }
struct T5: destruct { v: Int, f0: Buf<T0>[heap], f1: Buf<T1>[heap], f2: Buf<T2>[heap], f3: Buf<T3>[heap], f4: Buf<T4>[heap], f6: Buf<T6>[heap], f7: Buf<T7>[heap], f8: Buf<T8>[heap], f9: Buf<T9>[heap] }
struct T6: destruct { v: Int, f0: Buf<T0>[heap], f1: Buf<T1>[heap], f2: Buf<T2>[heap], f3: Buf<T3>[heap], f4: Buf<T4>[heap], f5: Buf<T5>[heap], f7: Buf<T7>[heap], f8: Buf<T8>[heap], f9: Buf<T9>[heap] }
struct T7: destruct { v: Int, f0: Buf<T0>[heap], f1: Buf<T1>[heap], f2: Buf<T2>[heap], f3: Buf<T3>[heap], f4: Buf<T4>[heap], f5: Buf<T5>[heap], f6: Buf<T6>[heap], f8: Buf<T8>[heap], f9: Buf<T9>[heap] }
struct T8: destruct { v: Int, f0: Buf<T0>[heap], f1: Buf<T1>[heap], f2: Buf<T2>[heap], f3: Buf<T3>[heap], f4: Buf<T4>[heap], f5: Buf<T5>[heap], f6: Buf<T6>[heap], f7: Buf<T7>[heap], f9: Buf<T9>[heap] }
struct T9: destruct { v: Int, f0: Buf<T0>[heap], f1: Buf<T1>[heap], f2: Buf<T2>[heap], f3: Buf<T3>[heap], f4: Buf<T4>[heap], f5: Buf<T5>[heap], f6: Buf<T6>[heap], f7: Buf<T7>[heap], f8: Buf<T8>[heap] }
fn u(x: &T0) -> Int { let y: &T0 = x; let z = y; 5 }
fn main() -> Int { 1 }
