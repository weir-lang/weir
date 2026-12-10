// corpus.md §5.K.168 R-canon-param-blanket-bounded ❌ R-DropRow: R-canon-param-blanket-other-bound with `T: canon(Consume)`: `Consume<T>` resolves through the bound, and `f<D>` resolves the blanket at `U = D`, whose glue needs `Fs`, outside `Consume`'s empty row
// Decision 5210 (R-Canon clause 11): the installation at the bounded `T` is not walked in `f` (its instances are, at each call), so `f` destroys no `T` and the one report is the call's R-DropRow, not an R-TypeBound beside it. Unchecked, the ambient monitor.
//~ ERROR R-DropRow @19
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
fn f<T: canon(Consume)>(t: T) -> Int {
    with h = canon Consume<T> { h.consume(t) };
    0
}
fn main() -> Int {
    with fs = FsLog { f<D>(D { x: 1 }) }
}
