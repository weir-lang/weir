// corpus.md §5.K.168 A-canon-param-free-heap ✅ R-Canon, R-DropRow: R-canon-param-free-region installed with the heap's `Free`: the declaration's own `U`, at `Box[heap] V`, is destroyable by the row's `Free` serving the heap (decision 5210; R-DropRow at the declaration from decision 2621)
// R-Canon clause 11: the pool `U`'s instance meets where the declaration resolves is the trait row serving the installation's region, here the heap's.
//~ OUTCOME value 1
effect Consume<Self_> { tail op consume(x: Self_) -> Unit row { Free }; }
handler DropIt<T>[fr: Free] for Consume<T> { tail consume(x: T) { destroy x } }
struct V: forget { x: Int }
struct P<U>: destruct { u: U }
canon<U> Consume<P<U>> = DropIt<P<U>>;
fn main[al: Alloc, fr: Free]() -> Int {
    let p = P<Box[heap] V> { u: new[al] V { x: 5 } };
    with h = canon Consume<P<Box[heap] V>>[fr] { h.consume(p) };
    1
}
