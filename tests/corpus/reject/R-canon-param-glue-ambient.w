// corpus.md §5.K.168 R-canon-param-glue-ambient ❌ R-DropRow: R-sched-point-canon-param-glue-loan's effect twin: at `P<D>` the canonical clause destroys a `D` whose glue performs `Fs`, which no installation of `Consume` supplies
// Decision 2621: the declaration's drop row of `P<U>` has no atom for its own parameter `U`, so the trait row's empty pool passed. Decision 5210: `U` is held where the declaration resolves (R-Canon clause 11): `f<P<D>>` resolves `Consume<P<D>>` for `f`'s installation, and `D`, the instance of `U` inside the `P<U>` the clause destroys, needs `Fs`, which `Consume`'s empty row lacks. Unchecked, the clause runs `D`'s glue and finds no `Fs` (ambient monitor).
//~ ERROR R-DropRow @17
//~ UNCHECKED violation ambient
effect Fs { tail op close(x: Int) -> Unit; }
handler FsLog for Fs { tail close(x: Int) { event("close") } }
effect Consume<Self_> { tail op consume(x: Self_) -> Unit; }
handler DropIt<T> for Consume<T> { tail consume(x: T) { destroy x } }
struct D: destruct { x: Int } drop[fs: Fs] { fs.close(self.x) }
struct P<U>: destruct { u: U }
canon<U> Consume<P<U>> = DropIt<P<U>>;
fn f<T: canon(Consume)>(t: T) -> Int {
    with h = canon Consume<T> { h.consume(t) };
    0
}
fn main() -> Int {
    with fs = FsLog { f<P<D>>(P<D> { u: D { x: 1 } }) }
}
