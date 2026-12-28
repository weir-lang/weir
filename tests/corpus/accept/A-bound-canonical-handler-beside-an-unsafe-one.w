// corpus.md §5.G A-bound-canonical-handler-beside-an-unsafe-one ✅ `put` performs on `canon Put<K2>`, whose clause has no `unsafe` code, whatever that of `Put<K>` has
//~ OUTCOME value 7
effect Put<Self_> { fallible op go(__self: &Self_, i: Int) -> Int row { Panic }; }
struct K: forget copy { n: Int }
struct K2: forget copy { n: Int }
fn idx[p: Panic](i: Int) -> Int { if i > 9 { p.panic("oob") } else { i } }
handler PutK[p: Panic] for Put<K> { fallible go(__self: &K, i: Int) { let n = unsafe { 1 }; idx[p](i) +% n } }
canon Put<K> = PutK;
handler PutK2[p: Panic] for Put<K2> { fallible go(__self: &K2, i: Int) { idx[p](i) } }
canon Put<K2> = PutK2;
pub fn put[p: Panic](i: Int) -> Int { with h = canon Put<K2>[p] { h.go(&K2 { n: 1 }, i) } }
handler Catch for Panic { raise panic(m: Str) { 7 } }
fn main() -> Int { with p = Catch { put[p](12) } }
