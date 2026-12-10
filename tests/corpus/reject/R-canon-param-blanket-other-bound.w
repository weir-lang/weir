// corpus.md §5.K.168 R-canon-param-blanket-other-bound ❌ R-TypeBound: `canon Consume<T>` at a `T` bounded `canon(Other)` alone resolves through the blanket `canon<U> Consume<U>`, so `f` destroys `T`, which `f<D>` holds to `T`'s empty pool
// Decision 5210 (R-Canon clauses 5, 11; R-TypeBound clause 9): only a `canon(Consume)` bound resolves `Consume<T>` through the parameter; a bound of another trait leaves it to the declaration, whose `U = T` is destroyed here. Unchecked, `D`'s glue runs without `Fs` (ambient monitor).
//~ ERROR R-TypeBound @19
//~ UNCHECKED violation ambient
effect Fs { tail op close(x: Int) -> Unit; }
handler FsLog for Fs { tail close(x: Int) { event("close") } }
effect Consume<Self_> { tail op consume(x: Self_) -> Unit; }
effect Other<Self_> { tail op other(__self: &Self_) -> Int; }
handler DropIt<T> for Consume<T> { tail consume(x: T) { destroy x } }
handler OtherD for Other<D> { tail other(__self: &D) { 1 } }
struct D: destruct { x: Int } drop[fs: Fs] { fs.close(self.x) }
canon<U> Consume<U> = DropIt<U>;
canon Other<D> = OtherD;
fn f<T: canon(Other)>(t: T) -> Int {
    with h = canon Consume<T> { h.consume(t) };
    0
}
fn main() -> Int {
    with fs = FsLog { f<D>(D { x: 1 }) }
}
