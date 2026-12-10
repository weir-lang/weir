// corpus.md §5.K.168 R-canon-param-glue-ambient-with ❌ R-DropRow: R-canon-param-glue-ambient installed concretely, `with h = canon Consume<P<D>>`: the installation resolves the declaration at `U = D`, whose glue needs `Fs`, outside `Consume`'s empty row
// Decision 5210 (R-Canon clause 11). An `Fs` in scope at the installation is no member of the row the clause destroys with. Unchecked, the ambient monitor.
//~ ERROR R-DropRow @14
//~ UNCHECKED violation ambient
effect Fs { tail op close(x: Int) -> Unit; }
handler FsLog for Fs { tail close(x: Int) { event("close") } }
effect Consume<Self_> { tail op consume(x: Self_) -> Unit; }
handler DropIt<T> for Consume<T> { tail consume(x: T) { destroy x } }
struct D: destruct { x: Int } drop[fs: Fs] { fs.close(self.x) }
struct P<U>: destruct { u: U }
canon<U> Consume<P<U>> = DropIt<P<U>>;
fn main() -> Int {
    with fs = FsLog {
        with h = canon Consume<P<D>> { h.consume(P<D> { u: D { x: 1 } }) };
        0
    }
}
