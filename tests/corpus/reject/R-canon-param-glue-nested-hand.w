// corpus.md §5.K.168 R-canon-param-glue-nested-hand ❌ R-DropRow: R-canon-param-glue-nested with `Use`'s instance written by hand, `canon Use<Q<P<D>>> = UseQ<P<D>>`, whose `Consume<K>` resolves `canon<U> Consume<P<U>>` at `U = D`, whose glue needs `Fs`, outside `Consume`'s empty row
// Decision 5210 (R-Canon clause 11): a declaration without type parameters is known whole, so what its handler installs in turn is held at it (`canon_glue`, `installs`), R-DropRow at the declaration; the verdict is the generic one's (decision 5072). Unchecked, the ambient monitor.
//~ ERROR R-DropRow @15
//~ UNCHECKED violation ambient
effect Fs { tail op close(x: Int) -> Unit; }
handler FsLog for Fs { tail close(x: Int) { event("close") } }
effect Consume<Self_> { tail op consume(x: Self_) -> Unit; }
effect Use<Self_> { tail op use_(x: Self_) -> Unit; }
handler DropIt<T> for Consume<T> { tail consume(x: T) { destroy x } }
struct D: destruct { x: Int } drop[fs: Fs] { fs.close(self.x) }
struct P<U>: destruct { u: U }
struct Q<K>: destruct { k: K }
canon<U> Consume<P<U>> = DropIt<P<U>>;
handler UseQ<K>[c: Consume<K>] for Use<Q<K>> { tail use_(x: Q<K>) { match x { Q(k) => c.consume(k) } } }
canon Use<Q<P<D>>> = UseQ<P<D>>;
fn main() -> Int {
    with fs = FsLog {
        with h = canon Use<Q<P<D>>> { h.use_(Q<P<D>> { k: P<D> { u: D { x: 1 } } }) };
        0
    }
}
