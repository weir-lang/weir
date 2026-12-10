// corpus.md §5.K.168 R-canon-param-dyn-region ❌ R-DropRow: R-canon-param-free-region-generic at a `dyn` box in the heap, which frees its environment there
// Decision 5210 (R-Canon clause 11): a `dyn` box's drop row is a `free` in its region (R-Dyn), which the row's `Free` serving the arena does not cover. Unchecked, the ambient monitor.
//~ ERROR R-DropRow @18
//~ UNCHECKED violation ambient
effect Consume<Self_> { tail op consume(x: Self_) -> Unit row { Free }; }
handler DropIt<T>[fr: Free] for Consume<T> { tail consume(x: T) { destroy x } }
struct P<U>: destruct { u: U }
canon<U> Consume<P<U>> = DropIt<P<U>>;
fn f<T: canon(Consume)>[fr: Free](t: T) -> Int {
    with h = canon Consume<T>[fr] { h.consume(t) };
    1
}
fn main[al: Alloc]() -> Int {
    let k = 3;
    let d = dyn[al] || -> Int { k };
    let p = P<Box[heap] dyn fn() -> Int> { u: d };
    let a = arena[al]();
    let n = with a { f<P<Box[heap] dyn fn() -> Int>>[a.free](p) };
    destroy a;
    n
}
