// corpus.md §5.K.168 R-canon-param-free-region ❌ R-DropRow: `canon<U> Consume<P<U>> = DropIt<P<U>>` installed with an arena's `free` at `U = Box[heap] V`: the declaration's own `U` is held where it resolves, to the row's `Free` serving the arena
// Decision 5210 (R-Canon clause 11): the clause destroys its `P<U>` with the trait row; `U`'s instance frees in the heap, which the installation's `Free`, serving `a`, does not. Unchecked, the clause reclaims the box with only the arena's `Free` (ambient monitor).
//~ ERROR R-DropRow @14
//~ UNCHECKED violation ambient
effect Consume<Self_> { tail op consume(x: Self_) -> Unit row { Free }; }
handler DropIt<T>[fr: Free] for Consume<T> { tail consume(x: T) { destroy x } }
struct V: forget { x: Int }
struct P<U>: destruct { u: U }
canon<U> Consume<P<U>> = DropIt<P<U>>;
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
