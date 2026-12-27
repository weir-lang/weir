// corpus.md §5.K.168 R-canon-row-free-generic ❌ R-Canon: R-canon-row-free-home installed through `f<T: canon(Consume)>[fr: Free]`: the call resolves `Consume<G[heap]>` in `f`'s `_`, the arena `fr` serves, and `DropIt` is region-bound, so the declaration's `_` binds there (decision 5210; R-DropRow at the `canon` from decision 2701)
// Decision 2701. An installation at an abstract `T` is a `with` of the trait bound, and `f<G>`'s call resolves `Consume<G>` with no capability in view, so only the declaration can hold the glue; it holds it to a Δ_inst serving no region. Decision 2907 (hole 2802): the row `Free` serves the installation's region, which the handled type `G[_]` does not name: R-Canon at the `canon` too. Unchecked, region-identity, as R-canon-row-free-home.
//~ ERROR R-Canon @17
//~ UNCHECKED violation region-identity
effect Consume<Self_> { tail op consume(x: Self_) -> Unit row { Free }; }
handler DropIt<T>[fr: Free] for Consume<T> { tail consume(x: T) { destroy x } }
struct V: forget { x: Int }
struct G: destruct { b: Box[home] V }
canon Consume<G[_]> = DropIt<G[_]>;
fn f<T: canon(Consume)>[fr: Free](t: T) -> Int {
    with h = canon Consume<T>[fr] { h.consume(t) };
    1
}
fn main[al: Alloc]() -> Int {
    let g = G { b: new[al] V { x: 5 } };
    let a = arena[al]();
    let n = with a { f<G>[a.free](g) };
    destroy a;
    n
}
