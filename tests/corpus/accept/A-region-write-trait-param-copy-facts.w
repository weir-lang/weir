// corpus.md §5.D.1 A-region-write-trait-param-copy-facts ✅ R-Spawn, R-OverflowFact
// `touch<T>` performs a trait op on `&T`, so it writes the storage behind its `T`; `main` instantiates `T` at the handle-free `K`, where that storage is none, so the call writes no region storage and `q.n < 4usize`, read through the borrow `q`, survives it to prove `byte_at(&b, q.n)` (R-OverflowFact clause 8, decision 666).
//~ OUTCOME value 0
effect Bump<Self_> { tail op bump(__self: &Self_) -> Unit; }
struct K: forget copy { k: Int }
handler Bump__K for Bump<K> { tail bump(__self: &K) { () } }
canon Bump<K> = Bump__K;
struct P: forget { n: usize }
fn touch<T>[b: Bump<T>](a: &T) -> Unit { b.bump(a) }
fn main() -> u8 {
    let b: Array[4] u8 = array_repeat(0u8, 4usize);
    let p = P { n: 2usize };
    let q = &p;
    let k = K { k: 1 };
    if q.n < 4usize { with h = canon Bump<K> { touch<K>[h](&k) }; byte_at(array_view(&b), q.n) } else { 0u8 }
}
