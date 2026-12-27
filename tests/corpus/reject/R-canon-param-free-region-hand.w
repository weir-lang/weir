// corpus.md §5.K.168 R-canon-param-free-region-hand ❌ R-Canon: R-canon-param-free-region's instance written by hand, `canon Consume<P<Box[heap] V>>`, installed with an arena's `free`: the declaration's `heap` binds to the arena the installation serves, which it is not (decision 5210, the hand-instantiation law of decision 5072)
// R-Canon clause 8: a region-bound handler's declaration resolves only where each region it writes is the installation's. Unchecked, the installation reads the declaration's `heap` as the arena it serves and is handed a box in the heap (region-identity, decision 16693).
//~ ERROR R-Canon @14
//~ UNCHECKED violation region-identity
effect Consume<Self_> { tail op consume(x: Self_) -> Unit row { Free }; }
handler DropIt<T>[fr: Free] for Consume<T> { tail consume(x: T) { destroy x } }
struct V: forget { x: Int }
struct P<U>: destruct { u: U }
canon Consume<P<Box[heap] V>> = DropIt<P<Box[heap] V>>;
fn main[al: Alloc]() -> Int {
    let p = P<Box[heap] V> { u: new[al] V { x: 5 } };
    let a = arena[al]();
    let n = with a {
        with h = canon Consume<P<Box[heap] V>>[a.free] { h.consume(p) };
        1
    };
    destroy a;
    n
}
